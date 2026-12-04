import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def c0M : Machine 4 := unpackMachine4 121797257
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e03f800d00c00cc03c43c2
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 249797257
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f08c3e03f800d00c00cc03c4002
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 313797257
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e03f800d00c00cc03c43c2
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 441797257
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e03f800d00c00cc03c43c2
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 569797257
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f08c3e03f800d00c00cc03c4002
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 633797257
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e03f800d00c00cc03c43c2
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 953797257
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0fe00ccc3300343c200c00cc03c4c3e
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 1145797257
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3e03f800d00c00cc03c43c2
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 1273797257
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc00fe000cc00f30003403c2000c000cc003c4303e
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 313837257
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e03f800d00c00cc03c43c2
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 441837257
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e03f800d00c00cc03c43c2
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 505837257
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd0c340cd3fc40f133c400d0f333f0033333000c3030c3c0031
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3033ffbcfe0ffbffe03f8f3efcf8c3e3c083c2f0f8cfe
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 633837257
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e03f800d00c00cc03c43c2
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 761837257
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303f80330f080cd0f34c3e03c40cc0f30cf000c0c303fc000d
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 953837257
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0fe00ccc3300343c200c00cc03c4c3e
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 1081837257
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0fc400d0c343cc00c00f003300f1
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330ff8ffe00cc0fe0f08c3e3cf8cfe
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 1145837257
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3e03f800d00c00cc03c43c2
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 1273837257
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cc0fe30f8f3e00cc3cd0c340cd03c403003303cc00343c2
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 249877257
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c0330fb3c23f080fec00b0f100f70cc00c00cc03c43c2
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 313877257
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03000f00303f8fc230fb0fe0f0b0f100f70cc00c00cc03c73c2
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 505877257
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cc3e03f803d00c00cc03c43c2
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 953877257
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f80fe30cc03d00c00cc03c43c2
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 1081877257
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3e03f803d00c00cc03c43c2
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 1209877257
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3e03f803d00c00cc03c43c2
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 441917257
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe030c3c230f8f3e03c403d00c0330033033d
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 505917257
noncomputable def c25tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc73cc00c433103330cc00c3030c0303cc
noncomputable def c25tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200f40fd0ff4cf1fcc40f1c3c7cf1
noncomputable def c25tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c25tll c25tlr
noncomputable def c25trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe30fbc3e03f8fc2f3083c2cf0bfc2
noncomputable def c25trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0cffef3f83fecffbffe
noncomputable def c25tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c25trl c25trr
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tll_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tll.values = true := by
  decide +kernel
theorem c25tlr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tlr.values = true := by
  decide +kernel
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c25tll c25tlr (by decide +kernel) c25tll_closed c25tlr_closed
theorem c25trl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25trl.values = true := by
  decide +kernel
theorem c25trr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25trr.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c25trl c25trr (by decide +kernel) c25trl_closed c25trr_closed
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 633917257
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c0c33cf80fe000c33d0f080f100c00cc00f4c3e
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 1081917257
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43f100f43cc00c03f003300f1
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03cccfe0f08c3e03f83fe
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 1145917257
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffe03cccfe30f80fe0ff83fd00f40fd03c403003303cc0fc43c2
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 1273917257
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30f08c3e03f803d03f43cc00c00cc03c43fd
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 1337765297
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f80fe03c403003303c2
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 2617773297
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3002003c430f10003403cc000c0c030003300031
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c03fe0003c00fe03f08303e3c0f830fe
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 2617781297
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34cf100340cd0f3003100c303003300f1
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ff800f033c0fe0f08c3ef0f8cfe
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 2617789297
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x2003c430f10003403cc000c0c030003300031
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0c3f803fe0003cf03e00f080fc20c0f800fe
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 2617813297
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3002003c430f10003403cc000c0c030003300031
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c03fe0003c00fe03f08303e3c0f830fe
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 2617821297
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3002003c430f10003403cc000c0c030003300031
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c03fe0003c00fe03f08303e3c0f830fe
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 2617829297
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd0f343f103c4cf100340cc0f300f000c30300fc0031
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0ff8ffe003fc3e03f83c2300830230f8cfe
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 2617861297
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40fd33f4c3df3c403df0f40f130c7c310f30030c0c00cc00c4cf1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033cffef3f83fefff80fe30fbc3ef008ffdfff4c020f08cfe
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 2617869297
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4cf100f40fd0f3003100c303003300f1
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cffe003c0cf03f8cfe0f08c3ef0f83fe
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 2617893297
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fd03c4cf10fc40cc0f300f000c30300fc0031
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3fe3ff800ff0f80fe30083c230f8cfe
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 2617901297
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff4cf10fc403d0f3003100c303003300f1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cffe003c0cf03f8cfe0f08c3ef0f83fe
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 3897765297
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e03f800200c00cc03c43c2
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 5305765297
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c4cf130083cc00c30300330031
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3fef0f80fe33f8003
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 5945765297
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c230f8cf1f3c7c020f30c3100c303003300f1
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf0ff8ffe03f8cfef3fbffe
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 7737765297
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f80fe03c403003303c2
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 9145765297
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02c3c4cf1ccc70310cc40f1cf330cc0f3300c00c30300330031
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000c3fecff800fc3fbc3e03f8fc20f0b3c230f8cfe
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 9401765297
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02c3c4cf1ccc70310cc40f1cf330cc0f3300c00c30300330031
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000c3fecff800fc3fbc3e03f8fc20f0b3c230f8cfe
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 9593765297
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30020c3080331003c430f10033003cc000c0c030300300031
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0033f00033000c3003003f830fe03f08303e3c0f803fe
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 9785765297
noncomputable def c48tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310f333cc00c40cc00c3030c0330cc
noncomputable def c48tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bcf1300b0f10cc733103c4cf1
noncomputable def c48tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c48tll c48tlr
noncomputable def c48trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f80fec3fbfc20f0b3c23f08c3e
noncomputable def c48trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033fffe0ffb3fe3ff8033
noncomputable def c48tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c48trl c48trr
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tll_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tll.values = true := by
  decide +kernel
theorem c48tlr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tlr.values = true := by
  decide +kernel
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c48tll c48tlr (by decide +kernel) c48tll_closed c48tlr_closed
theorem c48trl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48trl.values = true := by
  decide +kernel
theorem c48trr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48trr.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c48trl c48trr (by decide +kernel) c48trl_closed c48trr_closed
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 9913765297
noncomputable def c49tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310f333cc00c40cc00c3030c0330cc
noncomputable def c49tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c023308cf1ccc40f1c3c7cf1
noncomputable def c49tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c49tll c49tlr
noncomputable def c49trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec3f8cfef3fbc3e3f0bfc230f80fe
noncomputable def c49trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033cc333ffbffe00cfc33
noncomputable def c49tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c49trl c49trr
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c49t⟩
theorem c49tll_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tll.values = true := by
  decide +kernel
theorem c49tlr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tlr.values = true := by
  decide +kernel
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c49tll c49tlr (by decide +kernel) c49tll_closed c49tlr_closed
theorem c49trl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49trl.values = true := by
  decide +kernel
theorem c49trr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49trr.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c49trl c49trr (by decide +kernel) c49trl_closed c49trr_closed
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 10041765297
noncomputable def c50tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc03330cc0f330f000c303003c300c
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff133c43f1cfc40f1c0c4331ccc70f1
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f80fec3f8fc233083c2cf08c3e
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033fffe0ffb3fe3ff8033
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c50t⟩
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tll.values = true := by
  decide +kernel
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 10233765297
noncomputable def c51tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x3d94955900018001c35a405620093de6455588024f799000000000c50158d88000068b000060002da440000000000c0063620000030088d8800007890001600b45a44
noncomputable def c51tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0xb4458000000b446020001400002c38635500000b0e00054f652562405553d94958901588026035e5556200980d79006340003562555553d949589
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94501277033) c51tll c51tlr
noncomputable def c51trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xd89e0000090300668000070bc058d0002e2725623400098a08d89a000009035555493d98928018d0002d1560001802d144d8001524f6624a0155493d98928018d00002272
noncomputable def c51trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x56234024f662d636200024f7b88d8800093dec058d0093d98b01668000b711d636200024f6b0158893d948dd556224f6523756278000980fe236200024f6b
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95109403191) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 756307482) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x24f6402d10093c000b000240000), (unpackWindows 13 3 6 0x155620158a236258d88001655554055500055588d01634018d000180000), c51t⟩
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tll.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlr.values = true := by
  decide +kernel
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94501277033) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trl.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trr.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95109403191) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 756307482) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 10297765297
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e03f800200c00cc03c43c2
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 11705765297
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08cf10fc4c020f3003100c303003300f1
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c303003c0cf0ff8ffef0f80fe33f8003
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 12025765297
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e3c083c23fc40f133c4c020f333f0033333000c3030c3c0031
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003c0030c0c30f3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 12345765297
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf08c3ef3c4ff1f008c3103c40cc00c30300f30cf1
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c0330ccc00f0ff8ffe03f8cfef3fbffe
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 14137797297
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f08c3e03f80f100c0c3003300cd
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 14137813297
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40cf10ffc000cc0333030f00f3c00330000c0303003cc033f0
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc00fe033f8003f0c0f8333e00f340fcd00f083f3e
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 14137869297
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f08c3e03f80f100c0c3003300fd
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 14137877297
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f03f83c230f803f33f40f103f7c3000c0c300333cfd
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 14137893297
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f05e5b96c0352f96e5b00d4b80796c05c1601e5b02f0580796c05c1796e5b000030009a3c000c3ca68f2f058000180000000006017058000180352e00006000033729a3c
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040000f2d9995c16dcb6192f05b72d864352edcb61917058f2d864bc163cb6192f058003864000d96e5b417058003864352e000e190d4b8f2d864
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805803728) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800048e00000025e58000012f30201a83cb737406a372dcdd000194bcc0a0b8372dcada5e0dcb72b60b80f2dcad82e0000f2b69780003cada5e03cb72b406a0003cdd
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82e196e56de97865b95b701a996e6e9e0b800795b7a5e001e56de978000058f01a80002e9c00037297ce002796e52d80000f297ce82e0000163c06a0079ba7
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2550633654) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57858457) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65b900f2dcb4796b7291e5200240018000), (unpackWindows 8 3 5 0x352e03529784170bc16b82c0030000), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805803728) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2550633654) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57858457) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 14137909297
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f08c3e03f80f100c0c3003300fd
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 15417781297
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4031c0c4c31c3303cc00c303003333cc
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03370cd333700d33c7cf10034c0d
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbfc230fbc3e0f0b3c23f34c02f008fc2
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffff803f03ff3fe33fbcfe0ff8ffe
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 15417797297
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbd2e0000a040000003281bb9496b659257725ad96434ae0000a04ca525ad964529496b6590003000993400000000602e530000180019496b6591ca525ad964
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54ae04b5a59d2b812d696b9620001238000000969634ae04b5a5a9728000302000004b4c09d2b8009a35a5ca000e26552b8009a3595ca0000c08002800048e
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2573356513433) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54aed6e5d49d2bb5b9752bb94d6e552a57735b954a34aed6e5d48ca535b954a5294d6e552800335b954a95ca0025b1a97280096c60194d6e5529ca535b954a
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca9012dbb7bba404b6ede57a0000ba732a404b6edd4a9012dbb7bba496b737a57a25adcde32a496b73794a925adcde72a496b73780690000ba7
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28225232094) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3250083518102) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4b5a04b40048000), (unpackWindows 20 3 5 0xbd2ee95d52b9a5795e97749ca9295232a4034a5775dca7294a528ca500ca000d4b965728000), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2573356513433) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28225232094) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3250083518102) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 15417821297
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x310c0c400cc00f300fcc303c0c3f0000c0c030f00c0cff0
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd0cf34300d00c340f0d0cfc43ff1003c430f13c3c4000d
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe0c3f8303e3c0fbf03e0fc0803c20c008f0020cc080fc2
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc003f003fc03ff03ff83ffe00ff833fe3cff8fffe
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 15417837297
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdf008c0df3c4ff13334c3103c40cc00c30300f30cf1
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3fffff803f0cffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 15417861297
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4ffdf0f7cf130f4cfd03c4c31f0c40cc00c30300f30cf1
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fffffe0ff8ffe00fc0fe33f8c3ef0083c2f0fbcfe
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 15417869297
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7c02f3c4c3d33f4c3103c40cc00c30300f30cf1
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffefff803f33fbcfe30fbc3e03f83fe
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 15417877297
noncomputable def c68tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x194fcbe590065372f9643294dcbe5914a5372f964019496b6590ca525ad96400000000602e530000180000c00264d14a525ad964
noncomputable def c68tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x152ba5adae5adca000e26552b8009ab5bd6e0026ad400000032815294fcbe590d2b8000281bd6e0000a065728003899
noncomputable def c68tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 868991826276) c68tlll c68tllr
noncomputable def c68tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e58800048eadca0000c08000012d302000a000123af5bbf2fae554aedcbeb96f5bb72fae554aefcbeb965728000302
noncomputable def c68tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14a535b954a000cd6e552806535b954a3294d6e552a57280096c634ae04b5a5952b812d696bd6e04b5a5ab7280096c6
noncomputable def c68tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38550) c68tlrl c68tlrr
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254416759525) c68tll c68tlr
noncomputable def c68trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f5be5f97d6bd6ed6e5f58d2be5f97d654af97e5f58d2bb5b97d6019597e5528ca565f954a529597e552952bb5b97d6
noncomputable def c68trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7ab72fcde32a4dcbf3794a9372fcde95eadcbf37ab7aa5adcde32a496b73794a925adcde95ea96b7378069372fcde
noncomputable def c68trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28225232094) c68trll c68trlr
noncomputable def c68trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14a9012dbb795ea0002e9eb7a8000ba732a404b6edeb7abf2fcde32a4fcbf3794a93f2fcde95eafcbf3780690000ba7
noncomputable def c68trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7ae5f9bbf32a597e6efd4a965f9bbf95eb97e6efe57ab5b9bbfadea04b6edcca935b9bbf52a4d6e6efeb7ab5b9bbf
noncomputable def c68trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2575505218487) c68trrl c68trrr
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28251978974) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 912233802) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcbf2d6e5f97b72f4b5a04b40048000), (unpackWindows 15 3 5 0x17add52b9a57adeb2bd54a9195201a4a528ca500ca000d5b965728000), c68t⟩
theorem c68tlll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlll.values = true := by
  decide +kernel
theorem c68tllr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tllr.values = true := by
  decide +kernel
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 868991826276) c68tlll c68tllr (by decide +kernel) c68tlll_closed c68tllr_closed
theorem c68tlrl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlrl.values = true := by
  decide +kernel
theorem c68tlrr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlrr.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38550) c68tlrl c68tlrr (by decide +kernel) c68tlrl_closed c68tlrr_closed
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254416759525) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trll.values = true := by
  decide +kernel
theorem c68trlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trlr.values = true := by
  decide +kernel
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28225232094) c68trll c68trlr (by decide +kernel) c68trll_closed c68trlr_closed
theorem c68trrl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trrl.values = true := by
  decide +kernel
theorem c68trrr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trrr.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2575505218487) c68trrl c68trrr (by decide +kernel) c68trrl_closed c68trrr_closed
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28251978974) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 912233802) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 15417893297
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7c02f3c4c3d33f4c3103c40cc00c30300f30cf1
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffefff803f33fbcfe30fbc3e03f83fe
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 15417901297
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd0ff4c3df3c43f103f4c3103c40cc00c30300f30cf1
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fffffe0ff8ffe00fc0fe33f8c3ef0083c2f0fbcfe
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 15417909297
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7c02f3c4c3d33f4c3103c40cc00c30300f30cf1
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffefff803f33fbcfe30fbc3e03f83fe
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 15417917297
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7c02f3c4c3d33f4c3103c40cc00c30300f30cf1
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffefff803f33fbcfe30fbc3e03f83fe
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 16697765297
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cf130083cc00c303003300f1
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3fef0f80fe33f8ffe
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 18105765297
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1cf3303103c70cc00c303003303cc
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbfc230fb3c2f3c4c020f08fc2
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033ffbffe300c3fec3f8cfef3fb3fe
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 18361765297
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0fe000cc0303c43c200c000c0330c3e
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 18745765297
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f8cfe30fbc020f0bc3e33c7c3103c40cc00c30300f33cf1
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc3300ffffe0ff8ffe30cfc3f
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 20537765297
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3fe03f8cfe3ff83c203c43f1033003003c03f00f30c3e
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 21817765297
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30f80fe03c403003303c2
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 23225765297
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080f133c4c0203303cc00c30300030031
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff000c03f03fccfe30fbc3e03f83fe
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 23865765297
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3083c233c7cf1f0083cc30c400c00c303003300f1
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0fffffe00cc03ff3f83fef0f80fe33f8ffe
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 24825765297
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc73cc00c703103330cc00c3030c0303cc
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08c02330bcc2c3c4cf13cc7f3103c7cf1
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c81tll c81tlr
noncomputable def c81trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfef3f83fef0f80fe3f0bfc230fb0fe
noncomputable def c81trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0c03f03ff0c3fff8003030c3c3
noncomputable def c81tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c81trl c81trr
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81trl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81trl.values = true := by
  decide +kernel
theorem c81trr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81trr.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c81trl c81trr (by decide +kernel) c81trl_closed c81trr_closed
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 505765397
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc4c0200c40f133c73f0033333000c3030c3c03cc
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8303f3f83fe3ffbf3e03fbc3e0f08c3e3cf8cfe
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 8633765397
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03c0fe0ccccf303c43c200c0c0c0330c3e
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 21433765397
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf80f10fc43c233303cc00c00f00330fcc
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f0cfff3f0ccccf333f83fe3ff8ff3
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 2617797437
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc03f30fc33f0c3c00c3030f0c3c3c
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c4031cff0ffcfff00f1
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbfc230fb3c2f334c020f08fc2
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cffefff83fec3f8cfef3fb3fe
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 15417797437
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc03f30fc33f0c3c00c3030f0c3c3c
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c4c31cff0ffcfff00f1
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c86tll c86tlr
noncomputable def c86trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbfc230fb3c2f337c020f08fc2
noncomputable def c86trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefff83fec3f8cfef3fb3fe
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trl.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trr.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 1337837437
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13ff3ffcf3f00fc33f03fc30f03f0cfc00f000c3c30c3c3c3c
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f3ffbcfe0ffbffe03f83c230f8ccd3fc7ff1f334cfe
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 2617837437
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c3c230f80fe03f00f100c3c3030f0ccd
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 7737837437
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c0ccf0fff03f3c0f3f00c0f0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c3c3e00f08303e003f83ccd0cf3400f1003f00cfc0c3343fcd
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 10297837437
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc033f0333c3ffc0303c0fcf0f0f03f3c00330000c0f03003cc0f3f0
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c00fe0ccf83f3e033f80c0200f0833cd033c430cd0ff34303e
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 15417837437
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c4ff103c4ffcfff0cf1f3f00fc33f0c3c00c3c30f0f03fc
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ffff83fe3ff833f33fbc3e03f83c23337ccd30fbcfe
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 20537837437
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3c03c0030f0c3f30f3c0f3c
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f0ff80fe33f8ffe30fbfcd0f0bccd0fc4ccd3f34f3e
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 21817837437
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f000f10ccf03f3c003f0f3f03ffc0f0f0000c0f0303f3c0303c
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc3f3e003f80cfe00f08303e0c33433cd0ff34333e
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 2617877437
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc03f30fc33f0c3c00c3030f0c3c3c
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7031cff0ffcfff00f1
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbfc230fb3c2f3f4c020f08fc2
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefff83fec3f8cfef3fb3fe
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 15417877437
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf1fff03fc3ff3c3133f3c3c03f3c3000c303030f3cfc
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fe33fbcfe3ff8c3ef0fbc0233f7cfd0f080fe
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 1337917437
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3c230f80fe03f00f100c3c3030f0cfd
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 3897917437
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3c230f80fe03f00f100c3c3030f0cfd
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 7737917437
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43f3c003f00cfc3cfc0fff0000c0f03003cc0303c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf003f80cfe00f3c303e0c3f43ffd00f083f3e
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 9017917437
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc7ff3103cc43f31cfcc400fc303f0303c000c0f030cc0f3c0fc
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cff0f3c303e003f803cf0cf08f3c20c3f730fd00f0bf3c2
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part181
