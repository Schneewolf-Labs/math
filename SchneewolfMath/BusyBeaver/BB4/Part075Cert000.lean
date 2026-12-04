import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part075
noncomputable def c0M : Machine 4 := unpackMachine4 1537447207
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c00f030800000c4303
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 2817447207
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c00f030800000c4303
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 4097447207
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0c200000310008003
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 14337455207
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c00d0000c0000c40c2
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 14337463207
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c00d0000c0000c40c2
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 14337471207
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0030c0c0c300340020000c0000c40c2
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 14337479207
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f000c303030c00d0000c0000c40c2
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 14337495207
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c00d0000c0000c40c2
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 14337503207
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c00d0000c0000c40c2
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 14337511207
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0030c0c0c300340020000c0000c40c2
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 14337519207
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f000c303030c00d0000c0000c40c2
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 14337535207
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c03d0000c0000c40c2
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 14343943207
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c330c403d0000c0000c40c2
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 14347143207
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fc00300380ce0c0c03d00080310000c0030c40c2
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 14350343207
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c330c403d0000c0000c40c2
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 14356743207
noncomputable def c15tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc003c003f000c30003000000030000f0003300
noncomputable def c15tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c433310fcc40c310ff0000310c0c43c31
noncomputable def c15tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c15tll c15tlr
noncomputable def c15trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcce03cf400c2003380c3d0cfc43ff1000f4033d
noncomputable def c15trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0c3f00cfc0cc303f3803030030c003f
noncomputable def c15tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c15trl c15trr
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c15t⟩
theorem c15tll_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tll.values = true := by
  decide +kernel
theorem c15tlr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tlr.values = true := by
  decide +kernel
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c15tll c15tlr (by decide +kernel) c15tll_closed c15tlr_closed
theorem c15trl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15trl.values = true := by
  decide +kernel
theorem c15trr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15trr.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c15trl c15trr (by decide +kernel) c15trl_closed c15trr_closed
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 14359943207
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc43ff10c3c4033103cc43cf1000c433c00ff0030c00000030000f3003031
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0cc300c0c00c3000fc00ce00f3800c200cf40f3d033080fce
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 14363143207
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f003380c0300c0c003d00c0800310000030000c0c400c2
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 14366343207
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c330c403d0000c0000c40c2
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 14375943207
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0c0c0c333f80c203fbcfe30f7c3100f40310000c0030c7c3d
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 14379143207
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00803d30f7c3d00c4c310000c00f003c31
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0c300fcc3f33fbcfe30fbc3e03f8303
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 14382343207
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c403d30f40310000c00f000c31
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc30303f8cfef3f80c3
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 14388743207
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f10ffc400310c0c40f310cf000fc000000300000f003fc0
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc00c30330c003f003f80ffe03cf400c2033080303
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 14337551207
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308303030c03d0000c0000c4c02
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 14337559207
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc308cc20cf733d030b03100f4cc00000c0000c703d
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f330c03fc0fcf03030c303c00cc03cc0f0c3
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 14337575207
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0c0c33d03080c30cc4cc000c4f000000c00030003d
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 14337583247
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x45a2d6d25d1168800a97445a206d25d116f81ada3800000000401168800050845be00368e116fb5ada38
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22c06d3bf4004015dcd90010da77366d1901ad6d1b4640001aa408b000aec5b4640035b46d1935ad6d1
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c26tll c26tlr
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x114ee6dac08b369d8e70010aee6dac08b35aefc700100116c6c08b01aefc7022c057639c000773a40345a2d6b5d2800008a640345a20035d2800000453020000aee748800053b9d2245a206b5d2808b0002897
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37368844029) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x369d02bb4ee55dcb5b40368d6b40d6800d001401140010000), (unpackWindows 4 3 5 0x22c8b440040000), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37368844029) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 14337583267
noncomputable def c27tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf1333c4c0f1003c700f1033c43f0c000c433c00000030000c0330031
noncomputable def c27tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c000cc3c200f0b03c20cf0800c2c030b0f3dc00f40f3d30008c0c2
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c27tll c27tlr
noncomputable def c27trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c30330c00c333c0c3f03c030c330303c0f03030c00c030330c0f0f03
noncomputable def c27trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff0cffc3cfc00ffc03fc003fc00ff03c33330c03c330f0c0f3f
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199875) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c27t⟩
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tll.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tlr.values = true := by
  decide +kernel
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trl.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trr.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199875) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 14337583287
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf1333c4c0f1003c700f1033c43f0c000c433c00000030000c0330031
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0003c0f08c3c20cf0b00c23030b0f3dc00f40f3d0030803c2
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c28tll c28tlr
noncomputable def c28trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3030c0cc30fc0c00c3c030c0f03c3c0cc30300c0f03030cc0ccf03
noncomputable def c28trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff0cffc3cfc00ffc03fc003fc00ff03c33330c03c330f0c0f3f
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199875) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trl.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trr.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199875) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 14337583427
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d03c7ffc00c43f1f3f3c3c33f3c000000c0030f0ffc
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f0c303030c03f0308ffdfff7cfd03f4cfd0ff43c2
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 14337583487
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1084000040300100566b2400000453020000acd6c880000002281000000004011278000508449e002a390089000acbd
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x42b3595b0010011646e4f8800062b02240565f5c00066b64038b10000100df1600004030000229900c0890002797
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1684700922883) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xacab35001401140010000), (unpackWindows 9 3 5 0x11293e2893df164588621084200040000), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1684700922883) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 14337591207
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c03d0000c0000c40c2
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 14337599207
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c03d0000c0000c40c2
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 15620647227
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030cc31000000c00c40c2
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 15620647247
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030cc31000000c00c40c2
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 15620647267
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0ce000c30330c4002000000c00c40c2
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 15620647287
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0030c0c0c330c40c2000000c00c40ce
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 15620647327
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030cc31000000c00c40c2
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 15620647347
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030cc31000000c00c40c2
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 15620647367
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0ce000c30330c4002000000c00c40c2
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 15620647387
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0030c0c0c330c40c2000000c00c40ce
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 15620647447
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030cc31000003c00c40c2
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 15620647467
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c330c4c02000003c00c40c2
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 15620647487
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33b0cec308cf10308cc230c4031c0c703c000003c03f3c31
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00fc0c3c30cc3fcc0cc030c0c0030f3b3cec00cf03
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 15620647527
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc430f10c0c40ffc000c40331033f0003c003f003c00000000c003f0003fc
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0cc300c0c00c3000fc00ce00f3800c20cfc43ff1033080fce
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 15620647567
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030cc31000003c00c40c2
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 15620647587
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030cc31000003c00c40c2
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 15623855207
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030c00d000003130c40c2
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 15623895207
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030c00d000003130c40c2
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 15623935207
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c330c403d0000c0000c40c2
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 15623975207
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf400fd0cfc430f10f3c43ff100cc400310c0c403c00000000c003f000f31
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0cc300c0c00c3000fc00ce00f3800c200ff40ffd033080fce
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 15627047207
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0ce000c30300080c2000003130c400e
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 15630247207
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c0c2000003130c40ce
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 15636647207
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c433f10ccc43f310c3c43031030c40f00000000300000c43c31
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0330c003f030fc0fce00c0c0cce0030800ce00f3800c3
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 15639847207
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3083cf10cfc43ff100cc40f310000000310c0c430f1
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0330c003f00cfc03030033803ce03f3800c3
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 15643047207
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c0300c0c00c300c0800c20000000310c0c400ce
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 15646247207
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c0c2000003130c40ce
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 15652647227
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0fe0c0c0c300c4c31000300030300c2
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 15652647267
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f80003c0308c0c2003f8303130008003100000300cc00c400c2
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc00fc00c3c030cc0c3c0c0cc3033000c300300c0c3303
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 15652647287
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0fe030b0c2330b03130c4ccc0000c0c00c4cf1
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33fc30c03fc0ff3033c0f003cff80030c0c0c3
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 15652647327
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0fe0c0c0c300c4c31000000c30300c2
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 15652647387
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03f8303030cc310000c0c00c40c2
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 15652647447
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300ffcfe03f8cfe0c0cc31f0c7c3c0000c3c00c40c2
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 15652647467
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc30333fbcfe030c0c2f0c7c0200c400030f3c3c30c40fe
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 15652647487
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c4cfc0000c3cf0f3cfc
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe03fb0fe33f8cc2f3c40c2c30bcc2
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f00c303cc0c003cff8ffefffb003
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f030f0c300fc33f
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 15652647527
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303103cc40ffc0fff000310c0f000fc0000003c003f0033fc
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc00c30330c003f003f80ffe0ffc400c2033080303
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 15652647567
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03f8303030cc310000c3c00c40c2
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 15655855207
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0fe0c0c0c330c4c0d000300000c40c2
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 15655935207
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0fe0c0c0c330c4c3d0003c0000c40c2
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 15659047207
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc30333fbcfe030fc3e0308c3ef0c400000c4c31f0080fe
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 15662247207
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0c3f3f830300fc0c203f8c310000031f0c4cfe
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 15668647207
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc40f310cfc400310000003c003f003031
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0cc3000fc03030330800fe03ff800c3
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 15675055207
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00ff0030c030303c0c03c300f08300d00308003100000c0000c0c400fe
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 15675135207
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00ff0030c030303c0c03c300f08303d00308003100000f0000c0c400fe
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 15678255207
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0c0c0c30f0cc0d0308031000300030c40fe
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 15678335207
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0c0c0c30f0cc3d03080310003c0030c40fe
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 16897447207
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0c0c0c3300800000c40c2
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 708679227
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0f30c340c20338c0c00c4cc000030000030c31
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 711879227
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0f3033830d030803330c4c0c00c4c000003000330000d
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 715079227
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0330ccc00e00080c2033800d00c4c313300000c000c00303030d
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 724679227
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0ce0ccc30d30c4f310308f0c3300c0ccc00000c000300c300031
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 727879227
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0ce0ccc30d0cc4f3103080313030f0cc300000c0033003300c31
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 731079227
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cc03030f0ccc00f00000300030030c0
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303380330ccc3023cc400d0c340c2
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 734279227
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303cc30d03080ce303003100030003300c31
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 740679227
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303cc30d03080fe303003100030003300c31
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 743879227
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc4f0c00c033300ccc00030c000000c0000c00330c0
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030d0c037300d00c37000d0c0c7303100034c00d
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33003fb00fe303fb00c20cc37330d00308c0c2
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3ccccc00f3c03ccc333300cc0333c0ccc3333
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 756679227
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c4300c0fc3000310f30003c000000c0000c300c3c0
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3033f80333003cc0cc20fcc4030d0030800fe
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 759879227
noncomputable def c87tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d34002a8f354d000aa3ca6a800014a1bc6800aa3cd71a002a8f0004bff7c1800137fdf0601c68002a14000000004038da0000508001201170638da0000528
noncomputable def c87tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x71bfbfe971bc6feffa5cd71aa7fe971b4d29ffa5cd534a7fe9729a9dff7c40071aa7fe9729a9bff7c40a6a6053f1038d9bff7c40e3677fdf101bc6a9ffa5c
noncomputable def c87tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3906676784192) c87tlll c87tllr
noncomputable def c87tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1fbe38941c6a9f8e4da6a97fdf5f00000002281000022e38978da3ff7d7ca6a8ffdf5f38da014fd7c6d35fbfe97354d7effa5ca6a8053f5f38da5ff7d7c
noncomputable def c87tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd71a0029f45b4d000a7d1d535fbe39341c6800a7d16f1a0029f45bc6fef8e4dd71bfbe393754d29f8e4dd71aa7e3935b4d29f8e4d071bfbe3935b4d7ef8e4d
noncomputable def c87tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1908754320973) c87tlrl c87tlrr
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3695549872732) c87tll c87tlr
noncomputable def c87trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d35fbfefc754d7effbf1071bfbfefc5bc6feffbf1d71bfbfefc5b4d29ffbf1d534a7fefc5bc6a9ffbf10000a7fefc41c6a9ffbf1d71aa7fefc40007effbf1
noncomputable def c87trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa6b97fdfedb8da014f86aa6b8ffdfed800e5ff7fb6e3797fdfeda9ae014ffb60038ffdfed800e014ffb60000ffdcc080005ff7302e378053fedb8de3ff7fb6
noncomputable def c87trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c87trll c87trlr
noncomputable def c87trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd534a7c274c1c6fef09d36f1aa7c274f5c6a9f09d36d34a7c274c00008a64830001fb9920f8da5ff786ae368ffde1aa9aa3ff786aa6a97fde1a81c6a9f09d3
noncomputable def c87trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe3797fddb8e9ae5ff76e3e378ffddb8e9ae3ff76e300397fddb8f8de014f6e3a6b8053db8f54d7ef09d3d71bfbc274db4d7ef09d300380115b8c00e3ff76e3
noncomputable def c87trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1908843416019) c87trrl c87trrr
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2863133948010) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3662801840081) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x7eff53ff7fddffb814f001401140010000), (unpackWindows 11 3 5 0x14d738de001cd534da6a9aa71b4d71ade341c68000), c87t⟩
theorem c87tlll_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlll.values = true := by
  decide +kernel
theorem c87tllr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tllr.values = true := by
  decide +kernel
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3906676784192) c87tlll c87tllr (by decide +kernel) c87tlll_closed c87tllr_closed
theorem c87tlrl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlrl.values = true := by
  decide +kernel
theorem c87tlrr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlrr.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1908754320973) c87tlrl c87tlrr (by decide +kernel) c87tlrl_closed c87tlrr_closed
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3695549872732) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trll_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trll.values = true := by
  decide +kernel
theorem c87trlr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trlr.values = true := by
  decide +kernel
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c87trll c87trlr (by decide +kernel) c87trll_closed c87trlr_closed
theorem c87trrl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trrl.values = true := by
  decide +kernel
theorem c87trrr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trrr.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1908843416019) c87trrl c87trrr (by decide +kernel) c87trrl_closed c87trrr_closed
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2863133948010) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3662801840081) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 1985479247
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0c0c33fc00f00fc000300c033003000000c003c03cc0
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f100370f1ccc40f10fc4031c0c43cc0330ccc3f30331
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f08cc2030b0c20f0b0cd0f34f0d0c3730d03373cd
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf003c30fcc3f0f30fccf330ccf33303cf3f3
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 4545479247
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30c3c0c2330833300c70310000cc0303030d
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 8385479247
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc4c0f1330c40031300c4c3310cc30300c0f03030c0000000c000f3003f0c
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c00f30ff080333033cc30c20f308030d30fc4cff10030833c2
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 9665479247
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc4c0f1330c4c031030c4c3310fc303c0c0cc303cc00000030c00c0300031
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c00f30ff080333033cc30c20f308030d30fc4cff10030833c2
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 10945479247
noncomputable def c92tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30ccc3f03fc03033f003303c000000c003c03cc0
noncomputable def c92tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c370cd303430dcc373f1003733100c7031c3c700d
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c92tll c92tlr
noncomputable def c92trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ccc333308fc200cf3020308c02000b0020c0b0c2
noncomputable def c92trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfc03c30fcc3c3f3cfcc0f3ccccf33c3cc00f
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c92t⟩
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tll.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tlr.values = true := by
  decide +kernel
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trl.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trr.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 17345479247
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30cfc0c2330833300c70310000cc0303030d
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 21185479247
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c4ccf1000c4c03100cc4300c0cc300cc00000030c00f3003f0c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f00ccc00f3033cc0cc20cf0800c233fc4030d0c3083fc2
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 22465479247
noncomputable def c95tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x61b376e1321cbcddb84c872e576e130186addb84c872eb76e130004bb73a18872e00020b01868002814000000004021cb80008140012011686018695db84c
noncomputable def c95tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc361b9bb9b79786e6ee6de5e002bb9b70d8016ee6de5e005bb9b40002ddb9e10001376e78400008b4c2500000008a070d800005890001b9d30970d800aee6d
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3949222429313) c95tll c95tlr
noncomputable def c95trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b99920c00c016edb7061aedcdd0a1cbbb737420000229920c0003b73302872e0015d0b9784ddb9f1e5e0576e7c70d84ddb9f100000114c08186800b742
noncomputable def c95trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c39b9bb77ef0e6e6eddf0030edcdb4db0e00aeddfbc3802bb77db0e3b73bbbbc38edceeedb0e000bbbb6c380016eeef0e0005bbbbc38002eeec00c00456d3
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3337022903) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3356539861489) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9bb6b76caedbb73dcdc05b8057000b008a00140010000), (unpackWindows 8 3 5 0xbc38d87000c4397e5e186c01868000), c95t⟩
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tll.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tlr.values = true := by
  decide +kernel
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3949222429313) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trl.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trr.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3337022903) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3356539861489) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 23745479247
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333fc03030f0c3303cc00000c003c00fc0
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3700d0c3730dc3c73f100c7031ccc400d
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccfc200cc33333083c2cf340c2c30b3c2
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cff33f03ff3f303cf0f30fcc03f
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 705479267
noncomputable def c97tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300ccc300f0c00c030f000000003000cc00030c0
noncomputable def c97tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30dcc034030dc0c34c00dc00c4000dc0034300d
noncomputable def c97tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c97tll c97tlr
noncomputable def c97trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033000cf0033300cf00c2ccc34c00200308c0c2
noncomputable def c97trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc00f3c03cc333300ccf033330ccf3333
noncomputable def c97tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c97trl c97trr
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c97t⟩
theorem c97tll_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tll.values = true := by
  decide +kernel
theorem c97tlr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tlr.values = true := by
  decide +kernel
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c97tll c97tlr (by decide +kernel) c97tll_closed c97tlr_closed
theorem c97trl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trl.values = true := by
  decide +kernel
theorem c97trr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trr.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c97trl c97trr (by decide +kernel) c97trl_closed c97trr_closed
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 705479287
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c34030dc0c37000dc00c4000d30037300c3c300300c0c30000000c0033000cc3000031
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f3003cf00f30cccf033330ccf3333300cc0033c00cf00c2ccc3400c2303080333
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 743879367
noncomputable def c99tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4300ccc03000310c30330c0000003000cc000f0c0
noncomputable def c99tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc34030dc0c34c30d30034300dcc0c4000dc0037300d
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c99tll c99tlr
noncomputable def c99trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00fec03f8c0fe000fb003e0030b00c230308c03e
noncomputable def c99trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3ccccc00f3c03ccc333300cc0333c0ccc3333
noncomputable def c99tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c99trl c99trr
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c99t⟩
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tll.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlr.values = true := by
  decide +kernel
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99trl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trl.values = true := by
  decide +kernel
theorem c99trr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trr.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c99trl c99trr (by decide +kernel) c99trl_closed c99trr_closed
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 708679447
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3003c300f0f0c00000030c0cc300003c
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34030dc0c373031000c700310c0c4f031
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c100tll c100tlr
noncomputable def c100trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33b00ce30338c0c2ccc3400c2c030800ce
noncomputable def c100trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc00f3c03cc333300ccf033330ccf3333
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trl.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trr.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 711879447
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c34030dc0c37000d3c0c4000d3003400310c0f3303ccc30000000c00030c03c3030031
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303cc00f3c03cc3333c0cccc333ccccf0033cc33800333030b330d0030b00c20c3380333
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 715079447
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x313c300303ccc0f030c0000003000cc00330c0
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc37030d30c34c00d3c0c4000dc0034030d
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300330c33b30ce000ccc0c2c000800c2c0308c00e
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc00f3c03cc333300ccf033330ccf3333
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 724679447
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f13f0c4ff313c0c43f3c000c40c3100cf0303c0f0f030c0000000f000f3000f3c
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc0cf30ff3803ce03f3803330c338030d003083ff10cfc4f3f13ffc43cce
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 727879447
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0c2333833300c7c310000cc030f030d
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 731079447
noncomputable def c105tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa95dcb48d69a00170e35a6800bc3800125772d200048045b18000000004035a68000894069a000a2535a680008ac
noncomputable def c105tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35a6816ec70069a02bb1c35a680aec70069a05bb1c01aaaddcb48d6aa5772d20004addcb48002ab772d235aaaddcb48
noncomputable def c105tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114510646088) c105tlll c105tllr
noncomputable def c105tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd15d8d35d6b402e34d41ad0178d35d6b405e34d40003b96d2500000008a074d88000589000022db4941ad00b8d35
noncomputable def c105tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6b4ee5b55400d3b96d5506b4ee5b5575ad2dd8d35d6b457634d400d2dd8d3506b4b7634d40003b96d55
noncomputable def c105tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115181718837) c105tlrl c105tlrr
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3631529067137) c105tll c105tlr
noncomputable def c105trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1a6800b746d6b405bb8d81a68005746d69a0015d1800d016ee36003402bb8d81ad00aee36d6b402bb8d81ad016ee36
noncomputable def c105trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6b4b7725a800d2ddc96a06b4b7725ab5ad15dc96a000057725a800d15dc96a06b457725a80002ddc96a
noncomputable def c105trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3686826817350) c105trll c105trlr
noncomputable def c105trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35ad00056e30034b771b6c1ad2ddc6dbd6b4b771b6c1ad15dc6db0000ee4920c00d00456db00345771b6f5ad15dc6db
noncomputable def c105trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6b4ee4abac00d3b92aeb06b4ee4abaf5ad016e6e306b402b9b8f5ad00ae6e306b405b9b8c0003b92aeb
noncomputable def c105trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3688571647715) c105trrl c105trrr
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 9069699) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2ddc2bb805b8057000b008a00140010000), (unpackWindows 6 3 5 0x35ad035a0035ad341a68000), c105t⟩
theorem c105tlll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlll.values = true := by
  decide +kernel
theorem c105tllr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tllr.values = true := by
  decide +kernel
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114510646088) c105tlll c105tllr (by decide +kernel) c105tlll_closed c105tllr_closed
theorem c105tlrl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlrl.values = true := by
  decide +kernel
theorem c105tlrr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlrr.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115181718837) c105tlrl c105tlrr (by decide +kernel) c105tlrl_closed c105tlrr_closed
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3631529067137) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trll.values = true := by
  decide +kernel
theorem c105trlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trlr.values = true := by
  decide +kernel
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3686826817350) c105trll c105trlr (by decide +kernel) c105trll_closed c105trlr_closed
theorem c105trrl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trrl.values = true := by
  decide +kernel
theorem c105trrr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trrr.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3688571647715) c105trrl c105trrr (by decide +kernel) c105trrl_closed c105trrr_closed
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 9069699) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 740679447
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0f30308cfef3f8031f0c4c3c0000cc0f0f030d
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 743879447
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f3f0c00c0f030c0000003000cc00330c0
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c34f00d00c37000dc00c4f03100037c00d
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c107tll c107tlr
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03cc00f3c03cfc33300ccf03333cccf0033cc3f80033f0308f30d0030b00c20c3fbc033
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 4545479467
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3002cc34f0d303400dc03430d00c7cc030f3c000000c003303031
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30fc3ccf3303ccc0f0ccf03330cccc2030b0c200cf333
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 5825479467
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0df00830d003700dcc34c3c00c4cc00000c00f303031
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f03cf0f3303c333cccc033c308cc2c0ccf33
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 8385479467
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c333f0080c203cc0310c3403c0000cc030f0c02
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 9665479467
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3303c033f0080c20ccc0310034cc00000c0030f030d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 12225479467
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f0ccc0c200cc0f30c340310034cc00000c0030f3c02
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 14785479467
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc34f0d303400dc03430d00c7cc030f3c000000c003303031
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff0f33ccc0f330ff0330ccccc2030b0c200cf333
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 17345479467
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0c20ccc0f300c430d0000cc030f3c02
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 18625479467
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303130f3c3c00c4cc00000c00f003cc0
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc23c37f0df00830dc034c0df03730d
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccf033330bcc200cfc33
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3fc3cccf3f3cfc3f
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 705479487
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc37c00d3c034000d000c70031c0034303ccc303f0c0fc00000000c00330000c303303c
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03cc00f3c03cfc33300ccf03333cccfc033000cf0033c030bc30d3cc3400c2f0308f033
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 4545479547
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc00f00cc00203083330c340310034cc00000c0030f00cd
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 17345479547
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fcc02030833300c430d0000cc030f00cd
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 711879567
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0f303080ce00cc0310034cc00000c0030f030d
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 743879567
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x313c300303ccc0f030c0000003000cc00330c0
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34030dc0c34300d00037000d30037300d
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30033c03f8c0fe000ccc0c2ccc3400c2c030800fe
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc00f3c03cc333300ccf033330ccf3333
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 16065479587
noncomputable def c121tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x313c300303ccc0f030c0000003000cc00330c0
noncomputable def c121tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34030dc0c34300d00037000d30037300d
noncomputable def c121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c121tll c121tlr
noncomputable def c121trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30333c00ccc03300cccc0c2ccc3400c2c03080033
noncomputable def c121trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc00ffc03ff00f30cccf3333003ccc0f3
noncomputable def c121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c121trl c121trr
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c121t⟩
theorem c121tll_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tll.values = true := by
  decide +kernel
theorem c121tlr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tlr.values = true := by
  decide +kernel
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c121tll c121tlr (by decide +kernel) c121tll_closed c121tlr_closed
theorem c121trl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121trl.values = true := by
  decide +kernel
theorem c121trr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121trr.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c121trl c121trr (by decide +kernel) c121trl_closed c121trr_closed
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part075
