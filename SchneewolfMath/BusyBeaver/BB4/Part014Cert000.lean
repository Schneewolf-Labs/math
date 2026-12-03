import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def c0M : Machine 4 := unpackMachine4 2946369427
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc07030100007000130004c0c0000f000c0000003000c0303003c
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f300fc03c8c0f20c00c0032c00c8003d0cc073301c00f400f2
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 2) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 4226369427
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c07301000433cccf300100f30c03300f000000c00030303c
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f3c0f0f2300ccc3cccb0320ccb33dc0f433d00c80f2
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 15746369427
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x7c03c0ccf00cfc00300f0c0000003000cc000003c
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc00f20c00f30030ccf4003200c04003df00f7c032
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 17026369427
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c03f0cfc030003c0000c00f000c3c
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2300fc03f0f40320c0403d30f7c32
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 424777427
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307001300703c0000c0000f0001
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8032330403dc0f7032
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 427977427
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f7c3d00f4c3d03f40c1f0f000100f00003003c0030f03c1
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03fff8c030ff8cfef3f8ffef0f803e30f8c32fff4032f0c80fe
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 447177427
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100f033c0004f000000c000c00cc0
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300cf03030c03e0cf40320cc833e
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 1666385427
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf70013007c0100f303c00030003000001
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c03303f0f200cb03203c8cf2
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 2946385427
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303ccf203cb0f2f3cb03dc00403dc0f0000300003c0004032
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 4226385427
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f700100f703c0000c0000f0001
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303ccf2c0c80f2c3cbcf2
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 5506385427
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000403d0000c0000f0032
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 15746385427
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc007c0100f703c0000c0000f0001
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0330fccf2c0c80f2c3cbcf2
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 386393427
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330cf03030c3320cf4032300c00100f033c3c000003000300330003d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1666305527
noncomputable def c13tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc0f03c0cf00fc003030c00003000cc00cc0
noncomputable def c13tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc070013004301c3f33fc0cf333c03f0001
noncomputable def c13tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c13tll c13tlr
noncomputable def c13trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb33203cb0f2c0c8c320c3730d00c8332
noncomputable def c13trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccffc0ccc3300fc033c0cfc3
noncomputable def c13tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c13trl c13trr
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c13t⟩
theorem c13tll_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tll.values = true := by
  decide +kernel
theorem c13tlr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tlr.values = true := by
  decide +kernel
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c13tll c13tlr (by decide +kernel) c13tll_closed c13tlr_closed
theorem c13trl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trl.values = true := by
  decide +kernel
theorem c13trr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trr.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c13trl c13trr (by decide +kernel) c13trl_closed c13trr_closed
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1666385527
noncomputable def c14tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x231900d543822f4001aab34bd0006aac046403550e34b60000c180000000040000000d571022d800030600020006aac
noncomputable def c14tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x89aa8d498c746abaeb40458018d318e9600634c40021aaebad8e960355da0000000220100006ab880411d1aaebad
noncomputable def c14tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657138536) c14tll c14tlr
noncomputable def c14trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8d5d78ea000803556e88bd00005e2d2f4000178811d00d55a28c626aa3524002000058a0001575e24a31d00d55a2
noncomputable def c14trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c626aba57c0089aae95f04626aba57c04580066578c63575e3a804580003035e960000c0e3a58006657
noncomputable def c14tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75386157290) c14trl c14trr
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75324099913) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1aa6ab80030000), (unpackWindows 11 3 5 0x118e811d697a22f518c411880118e96022c0020000), c14t⟩
theorem c14tll_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tll.values = true := by
  decide +kernel
theorem c14tlr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tlr.values = true := by
  decide +kernel
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657138536) c14tll c14tlr (by decide +kernel) c14tll_closed c14tlr_closed
theorem c14trl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trl.values = true := by
  decide +kernel
theorem c14trr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trr.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75386157290) c14trl c14trr (by decide +kernel) c14trl_closed c14trr_closed
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75324099913) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 2946241527
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c040001c0004c00130300003c0000000c0c0303003c
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03cc0f20c00c300fc00c800f20cc073301000cb00f2
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 4226249527
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301c0f0001c004cc000000c0c30003c
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb0f2300c0323c0430dcc37032
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 4226265527
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301c0f0001c004cc000000c0c30003c
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb0f2300c0323c0430dcc37032
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 4226273527
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33013004301000433cccf300100f30c033033000000300030303c
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f030cc033c0ccc303c8332ccc80320c3730dc0cb0f2
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 4226289527
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33013004301000433cccf300100f30c03300c000003000030303c
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0f300c0f2c3c8f030cc8032c0c830d003700dcc37332
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 4226297527
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x301cc07001ccf0001300403cc0f30c000000c0330033c
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cf03c3c8c03330c332ccc80320c3730dc0c80f2
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 4226305527
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22abab2500006ab88040021abab25000000088048961aaaae42258aaaab900004aa220100015d4ab1004480d5d30011355574c000000d5710000000004000006a551000008001aa908960006ae4
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b3203555ad2ccd55556b00226aea56c044800665701135d4995c008aaba95b01120000c0c8961abacca2258aaeb3288960000c9a0009a9552280005756892000803552e92cc8000303
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872074) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x155d1abad4ab555406ad75255546aa80030000), (unpackWindows 4 3 5 0x225802240020000), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872074) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 4226313527
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c04301cc07001ccf0001300703c330003c0300000c000c00c30033c
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303cc03000f0033c0c0f20ccb33200cb00d0c3730dc0cb0f2
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 4226329527
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301c0f0001c004cc000000c0c30003c
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb0f2300c0323c0433dccf7032
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 4226345527
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf01fc043010007001cc07cc000f30c000000c0330303c
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33cbcf2300f03203cbf3dccf4f3d00cb0f2
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 4226353527
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c07001ccf00010c0403cc0f30c000000c0330033c
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f300cf03330f33203cb032ccf40320ccb0f2
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 4226369527
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c07001ccf00010c0403cc0f30c000000c0330033c
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f300cf03330f33203cb032ccf40320ccb0f2
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 4226385527
noncomputable def c27tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8254001a77370480d3c282254001a77004480d3c280000000040000000d36100008001a691f0480d3c28
noncomputable def c27tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22540002e68002000048a00013c55e49fb81a78aa5000069b08040021a78aa503e069e2a977b81a78aa5
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c27tll c27tlr
noncomputable def c27trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdee0034d3880f800d34e27ee0034d389fbdcf15dc20008034d2c8007cf15dc203f73c5770b7bdcf15dc2
noncomputable def c27trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef669e215c0fd9a788577ef669e215f704800654f4aae0000c0c044800654f7c12001953c0079a78857
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829507) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2239020141466) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x34f0034c0030000), (unpackWindows 14 3 5 0x37bdbf7b03f7bdc1fb801f0001f04a88956e097c1202240020000), c27t⟩
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tll.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tlr.values = true := by
  decide +kernel
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trl.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trr.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829507) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2239020141466) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 4226393527
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c03300f000000300cc000c0
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc070010cf333c0004c01
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c28tll c28tlr
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303c0c3300cf03c30c0f20ccb33200cb03d0cf733dc0cb0f2
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 5506257527
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f00c80f2c00c0010c040c00000c0000f000d
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 5506305527
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f00c80f2c00c0010c040c00000c0000f000d
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 5506385527
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f00c80f2c00c0010c040c00000c0000f003d
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 9346257527
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03203c8c03000430100000c000f000d
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 10632641527
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20038c03000430100000c000f0032
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 10667841527
noncomputable def c34tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f00fc33f003c00000c00f00c3c
noncomputable def c34tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c32f0c83013ff3ffc0004032
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c34tll c34tlr
noncomputable def c34trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cfbff2f3c83f23fc803e
noncomputable def c34trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f300fc03303cccf
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c34t⟩
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tll.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tlr.values = true := by
  decide +kernel
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34trl.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34trr.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 14466257527
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc07030100007000130004c0c0000f000c000000f000c0303003c
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff303fc03c8c0f20c00c0032c00c8300d0cc073301cc03400f2
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 15746249527
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc073010007001f007cc000f30c000000c0330303c
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330ff03203cb0f23c37f0dfc0430dcc34032
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 15746265527
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc073010007001f007cc000f30c000000c0330303c
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330ff03203cb0f23c37f0dfc0430dcc34032
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 15746273527
noncomputable def c38tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74f49731e5cb000125cc7972c2cf49731e5cb1d3da0002171c000000000080000000085d0102cf6800085c7000040002172c
noncomputable def c38tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x42c85cc520042cf0085d06869d3c021741a0b3da5cc3146010b3cc7974121a74f31e5d04800011730c5181d3da5cc31460
noncomputable def c38tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 837144648) c38tlll c38tllr
noncomputable def c38tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2cf69731461d442cf30c5126969d3cc31449a4010b7974203d0042c85d080f4f69d2174203d3da75e5d080f5a74f00001a2100000c314484442cf00001a210000085d01004010b797314803da75e5cc520000000000840100001e5d0100400045cc5182d
noncomputable def c38tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 271154731488384) c38tll c38tlr
noncomputable def c38trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2cf68021774c9d3da000007020001000002c29a74f79731a7910b3c85cc69e5a74f21731a7910b3de5cc69e4b3da00000702
noncomputable def c38trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3da1c0000200cb3d25cc30b5274f49730c2d48000431e5cb422cf68c79774c9d3da31e5dd320001002172d0800125cc30b52
noncomputable def c38trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 514408241814834) c38trll c38trlr
noncomputable def c38trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x3da75731e3d7cf69d00020f5f0042d731e3d7cf69879730c533da6085cc314c011879730c530042c00083d7da76031e5cc4369d800217310c42e031e5cc433d22de5cc78cc048b21731e333d22c85cc78cc048b79731e3310b800217310c011821730c53
noncomputable def c38tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1146756270083) c38trl c38trr
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 514409789462645) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x5cc78c7970085de5cc21731730c000200000), (unpackWindows 11 3 6 0xf69d74f68b3da74f48b3d200049a74f10b3c010b000100000), c38t⟩
theorem c38tlll_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tlll.values = true := by
  decide +kernel
theorem c38tllr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tllr.values = true := by
  decide +kernel
theorem c38tll_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 837144648) c38tlll c38tllr (by decide +kernel) c38tlll_closed c38tllr_closed
theorem c38tlr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tlr.values = true := by
  decide +kernel
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 271154731488384) c38tll c38tlr (by decide +kernel) c38tll_closed c38tlr_closed
theorem c38trll_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trll.values = true := by
  decide +kernel
theorem c38trlr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trlr.values = true := by
  decide +kernel
theorem c38trl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 514408241814834) c38trll c38trlr (by decide +kernel) c38trll_closed c38trlr_closed
theorem c38trr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trr.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1146756270083) c38trl c38trr (by decide +kernel) c38trl_closed c38trr_closed
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 514409789462645) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 15746289527
noncomputable def c39tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20b6bad37400009375a6b16d84dd69ac22daeb4dd016da000899c0000000040000001137100000eb4dc4000200089ac
noncomputable def c39tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c1689bacd60b68000a21011689bacd40005a6e20182da044dd400000002201000089b88048b68000a21
noncomputable def c39tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 598746412880) c39tll c39tlr
noncomputable def c39trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8044d6e96da0000382000800016288b6da6e8596c1769bacd48b6a26e85982da89ba1660b6da6e859
noncomputable def c39trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c173759b3db0580086cf01173759b3c04580004030008eb4d6e96d83ad35ba6d0e000100c04580086cf
noncomputable def c39tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569811674554) c39trl c39trr
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18751089461) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x13759d698113b4dc89b80040000), (unpackWindows 8 3 5 0x5b68b6c20b6916d6c16022c0020000), c39t⟩
theorem c39tll_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tll.values = true := by
  decide +kernel
theorem c39tlr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tlr.values = true := by
  decide +kernel
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 598746412880) c39tll c39tlr (by decide +kernel) c39tll_closed c39tlr_closed
theorem c39trl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39trl.values = true := by
  decide +kernel
theorem c39trr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39trr.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569811674554) c39trl c39trr (by decide +kernel) c39trl_closed c39trr_closed
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18751089461) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 15746297527
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8b68117768d2da045dda34b6ba9774000217752f316d85dd4bcc00080022eb00003a977400000000040000001177105b740022e708b6ba97740
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x45d2eee356e974bbb8d56dd5ddcc2d01168bbb8d5ba5a2eee3522da00034874b68000d2100008bb880400052ee2010000ee620440025ddcc2d
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23a975ba5b74ea5d6e8002000058a0008045d6e96dd01175ba22daee621a74b6bb98869d2da8bbb5448b6d2eed51d2db4bbb5456dd0000382
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x109d2eea736c274bba9cdba5ddd46df04268bba9cdb09a2eea7301160021b7dba580086df5b617772789ba380004030116000100c045ddd46df
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245904866) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 598781914449) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbbb8ea5c08bddd4a5dc8bb80040000), (unpackWindows 9 3 5 0x2dba5b6000434b6916d6e96022c0020000), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245904866) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 598781914449) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 15746313527
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b05a26ec35012a89ba1860b68000b21000089b88048b68000b21011689bb0d48b6811375882da044dd616db000899c000000004000000113710000800226b00000002201
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1160021b3eb0580086cf00093762abc9584dd8aaf85613762abe15801135ba6d8e000100c00201135ba5b6c0000e08002000058a2560044d6e80458000403
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2957792176225) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x22689b80040000), (unpackWindows 11 3 5 0xb6dab0a809585604ac20b6916dac16022c0020000), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2957792176225) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 15746329527
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc073010007001f007cc000f30c000000c0330303c
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330ff03203cb0f23cf7f3dfc0433dccf4032
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 15746345527
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c07c0100070010c07cc000f30c000000c0330303c
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcf2c3c8cf2300c032c0c8f3d0cf733dfcf40f2
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 15746369527
noncomputable def c44tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x909e6ab00020008aac0008d6e6ab00024db9aac00013cd604000043758100000000040000001158100000dcd60416fb0008a9c
noncomputable def c44tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6eb02010000000880400022b020100019ac0804045d613cbc0116d6b72f0045cdadcbc011709b72f08b78115858
noncomputable def c44tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 627161772) c44tll c44tlr
noncomputable def c44trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x201155c222de8ac27b56fb0000382000800016288b7c26d6e501168ac36f48b7b5ad6e522df36b5b948b7d6136e5
noncomputable def c44trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45d61b7d70116d6e5f5c045cdb97d7011709e5f5c045800040300093cd570800243755c27d8e000100c04580087d7
noncomputable def c44tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 594761154) c44trl c44trr
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599013722913) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1586e13ccdb96b730dd679ab735022b584d158426d9b5ad6b40040000), (unpackWindows 5 3 5 0x2df622de022c0020000), c44t⟩
theorem c44tll_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tll.values = true := by
  decide +kernel
theorem c44tlr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tlr.values = true := by
  decide +kernel
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 627161772) c44tll c44tlr (by decide +kernel) c44tll_closed c44tlr_closed
theorem c44trl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trl.values = true := by
  decide +kernel
theorem c44trr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trr.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 594761154) c44trl c44trr (by decide +kernel) c44trl_closed c44trr_closed
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599013722913) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 15746393527
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff30030c0fc00f2000cbc0320c00c030100004f001000f0000000300f0c0f00f0333d
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 17045441527
noncomputable def c46tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f033c3cf3f3c00f0c3c00000c00f03c3c
noncomputable def c46tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbc320ccbf3200043010ff0ffcfff0032
noncomputable def c46tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c46tll c46tlr
noncomputable def c46trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03330cc03f00cf03fc3bcce0fcbff2f03bfce
noncomputable def c46trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3f0ffc330fff3f
noncomputable def c46tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c46trl c46trr
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c46t⟩
theorem c46tll_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tll.values = true := by
  decide +kernel
theorem c46tlr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tlr.values = true := by
  decide +kernel
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c46tll c46tlr (by decide +kernel) c46tll_closed c46tlr_closed
theorem c46trl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46trl.values = true := by
  decide +kernel
theorem c46trr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46trr.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c46trl c46trr (by decide +kernel) c46trl_closed c46trr_closed
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 17051841527
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfc3cf3f3c03f0c3cf0f03c000000c000f033c
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fc8332fcc80f20c040323ff3ffc0007c32
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0ffce300fc033c3bf0e0038c0ef03bcce
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff30ffc3ff30cfc3ff0cf3f
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 17055041527
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c830100cbffc0ff0ffc0004cfcf0f00fc00f000003003c030f3cfc
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffc03ff38c03f03bcf20fcbff2f338c3f
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 17061441527
noncomputable def c49tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x225e032ead00021a799a40008bae669000057338100000000040000000d381000013cce04000200069a4
noncomputable def c49tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4bdab5ad7512f680cb5d44bda65ad750044ad75cbc225eb5aead004480d3cbc011265d72f12f680065cc
noncomputable def c49tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590450440884) c49tll c49tlr
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x112bae5f3c04480067cf011269e5f3c0448000303225e65d5b98897ad756e64bee0000c0c00257334c20008034d3080024f334c2000800012280000002201000069c08040006670201225e0002e6889780d36e6
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590423812572) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5d7269e56ba9975ae673ccc069ad6b32d6032c0030000), (unpackWindows 4 3 5 0x225e02240020000), c49t⟩
theorem c49tll_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tll.values = true := by
  decide +kernel
theorem c49tlr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tlr.values = true := by
  decide +kernel
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590450440884) c49tll c49tlr (by decide +kernel) c49tll_closed c49tlr_closed
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590423812572) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 17067841527
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc00043fc33f3cfc3ff0c3cf0f03c000000c000f00fc
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff300fc0330ffc3ef3f80f200cbc320fcbffe
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 17071041527
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x43013ff3cfc0ff3ffc03f0c3cf0f03c000000c000f0cfc
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcff300fcfefff83f2f0c80f2f0fbc03
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 17077441527
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc00043fc33f3cfc3ff0c3cf0f03c000000c000f00fc
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff300fc0330ffc3ef3f80f200cbc320fcbffe
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 17083841527
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x43013ff3cfc0ff3ffc03f0c3cf0f03c000000c000f0cfc
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff00fffe300cc3f0ff8cfef3f83f2f0c80f2f0f8ffe
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 17087041527
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x43013ff3cfc0ff3ffc03f0c3cf0f03c000000c000f0cfc
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff00cc3ff3ffcfefff83f2f0c80f2f0f8c03
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 18306241527
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f03c000000c000f00fc
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc03f00c0f20c040320fc8c3f
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 22146257527
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc0cd00c80f2000430100000c000f000d
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 23467841527
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3200043013ff3cfc0ff3ffc03f0c3cf0f03c000000c000f0cfc
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff300cffefffbc03f3f80fe33f8c3e03c83f2f0f83fe
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 421593547
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100f033c0004f000000c000c00cc0
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300cf03030c03e0cf40320cc833e
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 424641547
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c03c0c8cc100c803e0307001300703c000003c00070c1
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 427913547
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x320c0c800cd0000400c1033340c3c0f0f0003c000000c000c0f0333c
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c33f30c33033f00c03033cc0c30033c00c003e0f0c83332030f83c03
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 427977547
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd03f4cfd0ff40010304c3c000003cf0f03c1
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00cffef3f83fefffbc3e03f803e30cbc3230f8cfe
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 2997441547
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3010cc040301c0004c001c0c04003cc00f300c00000000c0303000001
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fcc03f003e303c8003e0c00f0032003c8c0c10030700c1000cb00f2
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1723841547
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c01f0040c1c0f0001000300000f3001
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c03ec0f8c03c3c8cf200cb03203cbcf2
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 3003841547
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13304001000003cc0f3001
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0f8c03303fcf203cb0f233c803e
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 4283841547
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0c13307cc10007001000003cc0f00c1
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0f8c03303fcf203cb0f233c803e
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 15803841547
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc10007001000003cc0f3c01
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff03e300cc3f33cbcf2c0c80f2c3c803e
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 447041547
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3300c03e0cf8f0300c8001030403c00003000cf0332
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1666241567
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf007001300703c000300000f0001
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303ccf2c0c80f2c3cbcf2
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 2946241567
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f00100cb03c000003c00040f2
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 4226241567
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c03c0cb00100cb03c000003c00040f2
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 5506249567
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000400d0000c0000f0032
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 5506257567
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000400d0000c0000f0032
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 5506265567
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000400d0000c0000f0032
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 5506273567
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f2000f003000400d0000c0000f0032
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 5506289567
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000400d0000c0000f0032
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 5506297567
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000400d0000c0000f0032
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 5506305567
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000400d0000c0000f0032
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 5506313567
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f2000f003000400d0000c0000f0032
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 5506329567
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000403d0000c0000f0032
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 5506337567
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f70013007c0100f303c0000c00f000001
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fcf2c00cc0303cb0f2f0f4032c0c8cf2
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 5506353567
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000403d0000c0000f0032
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 5506369567
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f00c80f2c00c0010c040c00000c0000f003d
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 5506385567
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc03000403d0000c0000f0032
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 5506393567
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc800100f40323c0003c0000c000c0033c
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30ccc3303cf03c00cc03cc0c0c3
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 9346337567
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c0100f703d0007001000003cc0f0c01
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c03303f0f200cb03203c8cf2
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 10664641567
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbc0100cb0320007001000003cc0f0c01
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0f8c03303f03e33cbcf200f8c3e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 14466249567
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30370013007c0100f303c0003000f000001
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3c8c0330ff0f200cb03203c8cf2
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 14466257567
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc0330fccf203cb0f2f3cbc0dc004c0dc0f0000f00003c0004032
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 14466265567
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037001303703c0003c0000f0001
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0330fccf2c0c80f2c3cbcf2
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 14466273567
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc00300c80f2c00c0010037c000000c0000f0c0d
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 14466289567
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c80f2300c0010003c0000f0c0d
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 14466297567
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203c8c03000400d0003c0000f0c0d
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 14466313567
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc00300c80f2300c0010037c000000c0000f0c0d
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 14466337567
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dc007c0130f703c0003c0000f0001
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0330fccf2c0c80f2c3cbcf2
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 15746241567
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f300cc3f33c80f2c3cbcf200cb001f00703c000003c0007032
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 17045441567
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc80f2f0c800100c83323cf3c3c0cf003c000030030f3f3c
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f330fcc3f0ffc033c0fcce0338cce300ff03
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 17055041567
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf203c8cf20cc8032f0cbf32fcf033c3cf0c3c000003cf0f0001
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcc330fc33ffc0c3033c0cc03333bccef00ccc3
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 17077441567
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcbc320004ffcfff0301f3f3c3c33f003c00003c030f03fc
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc03fff8c0330ffcfe0ff80fe0fcbc3e33f8ffe
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 17087041567
noncomputable def c99tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8f3cfcf000130f3c3c000030000f033c
noncomputable def c99tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0fbf3e03fbcf20ccbf3203cbff2
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c99tll c99tlr
noncomputable def c99trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc3f30c3c3f00cf033ffbffe300ff03
noncomputable def c99trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f30ffc3f3cfccff
noncomputable def c99tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c99trl c99trr
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c99t⟩
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tll.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tlr.values = true := by
  decide +kernel
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99trl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99trl.values = true := by
  decide +kernel
theorem c99trr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99trr.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c99trl c99trr (by decide +kernel) c99trl_closed c99trr_closed
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 18325441567
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323cf000100c8c3c000030000f033c
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f330fcc330fcf030338c03f00ff03
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 18328641567
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fc0f20338c030004301000003c30f0032
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 18335041567
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200040320cc833c000003c30f0f3c
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f330fcc330fcf03300fc030c0ff03
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 18357441567
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc8301fff000100cbc3c0ff003c00003c030f0ffc
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffffe300c3fe33fbcfe3ffbc03
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 18360641567
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fc0f203f8c0300043c1000003c30f0032
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 18367041567
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf203f800100c833230f033c000030000f0f3c
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcfc3ff0cc3f330fcc3f00cf03fc0c3c3
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 22146337567
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4c3df0f40fd0007001000003cc0f3c01
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcf2300cc3f03cb0f2f3f4032c0c8cf2
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 386241587
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330c332300cf030cf0001000030000f0032
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1730369207
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0100f4301c004c01cc070c0330330000030000300001
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cf03c3c8c03330c332ccc80320cf733dc0c80f2
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 3010369207
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3010cc04c00100c0703013030000010000000c0c03030001
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03cc0f20c00c300fc00c800f2000f7003d000cb00f2
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 2) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 4290369207
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f433dcc04f0100f4001c0070c000000c03300301
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3cc033c0ccc3ccc80f200cb0320ccb0f2
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 5570369207
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733d00f73013c0703d3004001c0070c000000c03300301
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3f0c3cc0cf03330f0f2c00f332c0c833203c8c03
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 8130369247
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03203c8c03000430100000c0003003d
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 8130369447
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0100f4301c004c01cc0403cc0f30c000000c03300001
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cf03c3c8c03330c332ccc80320cf733dc0c80f2
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 10728769207
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d0cf4f010c0730100f4001c0070c000000c03300c01
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cf03c0f8c03330c0f2c3c833200cb032ccc803e
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 14530369247
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f30f403203c80010c040c00003c00033003d
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 14530369367
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40010c0403d0303cc00003c00fc000cc
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3c0ccc330fc0f23cf40320cc8c03
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 14530369447
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f30f403203c80010c040c00003c0003f003d
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 15810369227
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0400013c004030c0000000c03c3000ccc
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc3003cc00fc032f00f4333d000c800f2
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 2) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 15810369427
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0400013c004333c0000000c03c3000cfc
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc3003cc00fc032f00f4333d000c800f2
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 15810369447
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fc3003cc00fc0320ccf40032003c8003d3c0040301033f0000000300f0c000007c03d
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 15810369527
noncomputable def c121tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x116d6b7af00024dbdbac000909f6eb0002661fbac00010fde04000001198100000000040000037b781000013ede04000235bdbac
noncomputable def c121tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8ba8000d210001fbc080400023302015d7400232740000002201011709b7af0045e613ebc22ea04661a000076f0201
noncomputable def c121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18737716924) c121tll c121tlr
noncomputable def c121trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x237b75c222de8cc27f575d0000382000800016288b7c26d6f501168cc3f548b7b5ad6f522df36b5bd48b7e6136f5
noncomputable def c121trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x458008ae7011736f5f7c045c27d7df0117987df7c045800040300090fdd70800201195c2ae8e000100c045b5bd7df
noncomputable def c121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 620459458) c121trl c121trr
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536906925) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1987e13ecdbd6b7a04661fbcfb76f6f984d198426d9b5ad6b40040000), (unpackWindows 5 3 5 0x2eba22ea022c0020000), c121t⟩
theorem c121tll_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tll.values = true := by
  decide +kernel
theorem c121tlr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tlr.values = true := by
  decide +kernel
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18737716924) c121tll c121tlr (by decide +kernel) c121tll_closed c121tlr_closed
theorem c121trl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121trl.values = true := by
  decide +kernel
theorem c121trr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121trr.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 620459458) c121trl c121trr (by decide +kernel) c121trl_closed c121trr_closed
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536906925) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part014
