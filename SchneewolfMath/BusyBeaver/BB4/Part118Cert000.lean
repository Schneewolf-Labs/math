import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c0M : Machine 4 := unpackMachine4 423041217
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00200fb03e03070c100c30303004cc1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 8295041217
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc000cc0030c00cc002000c0300100304003e
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 9575041217
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00fc00c03e000cc0300080c1c30700100c00013007002
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 14695089217
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3073cc1cc30400c10c3040cc10c0043330cccc33030000c0303000cc33001
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc03f0c00f00033000f300300cf8003e300f8cccd303340ccd30008c33e
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 14695097217
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3c040c1c30430100c0c303007301
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc00cc0300fc03ec0080c2c308003
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 14695105217
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1643000040322c80000c08002000058e00012be184800000032010000000060004a8112bb8011600008040022257c55
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x18895e18c002224eaaf00012bc24cc04581127130001242100c00042484030001784900c8b2000891b
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34636803) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2257bc24044a5784248921084200040000), (unpackWindows 4 3 5 0x11645900020000), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34636803) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 14695177217
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f04c3d03070c100c0c3030043c1
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc00cc0300ff0fec00803e03f8003
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 14695193217
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x887322bc0003a7561322c80021c6c0004eac4030000c42100c00055884030116043984d643000040322c80000c08002000058e0000000c80400000001800122043a6c004580002010008874eb140002108403
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3a7543a6043a7565588621084200040000), (unpackWindows 4 3 5 0x11645900020000), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 21095057217
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100343c103070c1cf04001c0070f000c00f033c0c01
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff003c3f8003300f00200fb3cd03343cd00080fe
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 21095065217
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc130370c10f073c133c0c0100c00f0c3c00c1
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff003300c03f03fb0fecf3700200f8003
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 21095073217
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34c0d33373c1c3043c13f04c01cfc0ff033c003003c30f00fc00c1
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f300c03f03fc0030ffb3fe03f8fcdc00803ec3fb003
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 21095097217
noncomputable def c11tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cc04c010c04f0100043f0cfc30f000c00f033c3001
noncomputable def c11tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f34ccdcc34f0d0f3700d3034fc10f073c1003430d
noncomputable def c11tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c11tll c11tlr
noncomputable def c11trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfec3f833e00fb03eccfb0c20f0b302c008302030b3c2
noncomputable def c11trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fff03f0f0c03f0cfc303cc0f003cff8003300c0c3
noncomputable def c11tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c11trl c11trr
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c11t⟩
theorem c11tll_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tll.values = true := by
  decide +kernel
theorem c11tlr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tlr.values = true := by
  decide +kernel
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c11tll c11tlr (by decide +kernel) c11tll_closed c11tlr_closed
theorem c11trl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11trl.values = true := by
  decide +kernel
theorem c11trr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11trr.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c11trl c11trr (by decide +kernel) c11trl_closed c11trr_closed
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 21095105217
noncomputable def c12tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c13c040c1c3043f0cfc30f000c00f033c0c01
noncomputable def c12tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c08fcdc00830233343cd3f04c0d3c373cd
noncomputable def c12tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c12tll c12tlr
noncomputable def c12trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc030ffb3fe000f33e03fb03ecf0803e0cfb0fe
noncomputable def c12trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc03fc0fc33fc30c3c3cc0cf03030f3c3
noncomputable def c12tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c12trl c12trr
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c12t⟩
theorem c12tll_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tll.values = true := by
  decide +kernel
theorem c12tlr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tlr.values = true := by
  decide +kernel
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c12tll c12tlr (by decide +kernel) c12tll_closed c12tlr_closed
theorem c12trl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12trl.values = true := by
  decide +kernel
theorem c12trr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12trr.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c12trl c12trr (by decide +kernel) c12trl_closed c12trr_closed
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 21095113217
noncomputable def c13tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c013c040c133c03f000c00f0c3c33f0
noncomputable def c13tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3302c30b3cd3f370023c34ccdcf04fc130343cd
noncomputable def c13tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c13tll c13tlr
noncomputable def c13trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300c3fecff8003ccf80fe00fb03e0cfb0fe
noncomputable def c13trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc33fccfc0ff0f0c03fcc0cf03030f03f
noncomputable def c13tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c13trl c13trr
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c13t⟩
theorem c13tll_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tll.values = true := by
  decide +kernel
theorem c13tlr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tlr.values = true := by
  decide +kernel
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c13tll c13tlr (by decide +kernel) c13tll_closed c13tlr_closed
theorem c13trl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trl.values = true := by
  decide +kernel
theorem c13trr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trr.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c13trl c13trr (by decide +kernel) c13trl_closed c13trr_closed
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 21095177217
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfd30f73c13f040fdc304c0103070f000c00f033c03c1
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff003cff8003300c0fec3fb002cff4ffd00f83fe
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 21095185217
noncomputable def c15tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cfc0ff03004cf000c00f0c3c03f0
noncomputable def c15tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4c3d0f073c13f04cfd
noncomputable def c15tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c15tll c15tlr
noncomputable def c15trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffb0fe0ff803e0f0b3c23f080fe
noncomputable def c15trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fc00cc0300fc0ff
noncomputable def c15tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c15trl c15trr
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c15t⟩
theorem c15tll_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tll.values = true := by
  decide +kernel
theorem c15tlr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tlr.values = true := by
  decide +kernel
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c15tll c15tlr (by decide +kernel) c15tll_closed c15tlr_closed
theorem c15trl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15trl.values = true := by
  decide +kernel
theorem c15trr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15trr.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c15trl c15trr (by decide +kernel) c15trl_closed c15trr_closed
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 21095193217
noncomputable def c16tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c16tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30b3c23ff7002cc08cfd0ff4c3dcf04fc13cf73fd
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c16tll c16tlr
noncomputable def c16trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f303000f003300f0fe0ffb33ec0f833e03fb3fe
noncomputable def c16trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0ff3c3030c3c33f0c33f
noncomputable def c16tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c16trl c16trr
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c16t⟩
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tll.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tlr.values = true := by
  decide +kernel
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16trl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16trl.values = true := by
  decide +kernel
theorem c16trr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16trr.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c16trl c16trr (by decide +kernel) c16trl_closed c16trr_closed
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 22375041217
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff003c0f8003300ccc1c0080c100c0c01c30403e
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 23655041217
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc00c03e000cc03c30b00203080c100c0c01c304cc2
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 743049537
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04c0103070c103c30f000c303030c003c
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf03e03fb0fec3370023f04c0d033403e
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 21223073217
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c0c0100c0c3003c00c1
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f8033c0cc03e03370cdc0080fe
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 743089217
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3040cc10030700c10c304c3300c0040330000c03030c0cc33001
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfb0033300f8033ec0cfb00cd3000b3cc1333043cc100334003e
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 2023097217
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c03e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 3303097217
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0100c0c300004301
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e00cc0c2c334002c00b0c2
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 4583097217
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303007301
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e00cc0c2c334002c00b0c2
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 5863097217
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c03e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 8423097217
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0100c303030c0301
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00fb03e00cc0c203370cdc00b0c2
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 9703097217
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c0700100c0c300004c01
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30803e00cf00203370cd00080c2
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 10983097217
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303007301
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e00cc0c2c334002c00b0c2
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 12263097217
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303007301
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cf0c2c337002030803e
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 14823097217
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 16103097217
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 17383097217
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3c040c1c30430100c0c303007301
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033c0cf0c2c008c02030803e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 21223097217
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073013c070c13004001c0040f000c0c30c3c0301
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f03fb0c200fb0fec00b0cd0008c0d003700d03340c2
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 22503097217
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 23783097217
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 743105237
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03070c13304c0c00c303030c0c01
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0f803303ccf02c008302cc0803e
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 743105257
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033700100c0c303030c01
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303ccf02c008302cc0803e
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 743105277
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303ccf020c0b30200fb0cdc3040cd300403030c0c0c0307002
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 743105297
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10334c0100c0c3030300c1
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03e0c0b3023c08033
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 743105337
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c0103070c1003300c00c303030c0c0c
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf03e00cc0f3cc08f02c3370020c0803e
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 743105357
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33400dc0340cd30040c100c0c3030330c1
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3cc08f02c008c020c0803e
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 743105377
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10334c0100c0c3030300c1
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cc03e0c0b3023c0b03e
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 743105437
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33370c133040cd30f0c0100c0c30f0c00c1
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf33e00cc0f300fb03e0c0b3023c0833e
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 743105457
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c10334c0100c0c3030f3c01
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cff020c0b3023c0803e
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 743105477
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3040cdc334c0100c0c3030f00c1
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cff020c0b3023c0803e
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
noncomputable def c46M : Machine 4 := unpackMachine4 743105497
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf337002c337cc10334ccdc304c010307c3000c0c3030f0cc1
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc0333cfbf3ef0cf03e0cfbf02cc08f0200fb33e
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 743105537
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fcc3f0cfccfc0ff000c0c300fc0c3c
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3373c13f04c0dc304cc13ff0c0103043c1
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3023c0803e3f3700233343cdcf34302
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f30ffb3feccf80fec3f8033
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 743105557
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303ccf020c0b30200fb0cdc3040cd300403030c0c3c0307002
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 743105577
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008c0d03370cd30040c100c0c3030f30c1
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c3f803303cf03ecc08f0200f80fe
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 2023113217
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc334c0d03343c103070c1cf07ff00fc0ff033c003030c00f0f3c0c01
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f3ccc333cccc00f0ff803e03f8fcd0f373cdc008033
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 3303113217
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd0f040c1c304c0d0004ff0ffc0cf000c0c30f3c0c01
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f3ccc333cccc00f0ff803e03f8002cf34fcdc008033
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 4583113217
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf370cd30340cd33340c1ffc0c01f3c003030c0cf03fc30c1
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f30f033f00f3ccc00f0c3c3330ff803300fb00203083c203fb333
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 8423113217
noncomputable def c53tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x3643640035ce6d80010d5402a0457780043648a044e6d80d90d92281139b600043640035ce6d8000000175e2811100043642a044e6d80d918240000003000000000000000c00d106240000003000000004578a04440d90d90a81139b60
noncomputable def c53tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x10d48d5d78a0464243523575e28119090d48d0002a0464043523515e28119090d48d4578a04640010d5400035d7883643550000d75e2043447400000d7880043555e28115de0d90d5578a04577890d91d0000035e20435234000a81190
noncomputable def c53tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 977515590698948472) c53tlll c53tllr
noncomputable def c53tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x90d48d00a81190e443523578a0464390043525e281178d4d90d4978a045e3510d48d00a81190e643646000000e22500435200a81178d5236434000000a0d000000000003100400000178a04440110d1060000038894d90d4802a045e35
noncomputable def c53tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0xd90d9000035e27548d90d00000a920400043400d75e25548d90d0035d78954010d1000035e27548d90d2a0457895400043628115e25510d48d0000d790e643523400035e43900010d2a0457895523643628115e255
noncomputable def c53tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2609030418015740985) c53tlrl c53tlrr
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 73942156968961) c53tll c53tlr
noncomputable def c53trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x3523640002a0351800001115e280d460043440000001808000010000000d0e36436400000060a9236436044e6d29100010d0d739b4a4523643435d78a48148d90d8115e2920400043435d78a48100010d81139b4a4523643435ce6d291
noncomputable def c53trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x10d90a8115d88a3643642a04576228d90d4a281138d6e0043520035ce35b8d90d4800d738d6e0043522a044e35b8d90d48a81138d6e0000045d78a03518d48d9175e280d463523640000033578010d4a281138d6e
noncomputable def c53trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 957253589433584966) c53trll c53trlr
noncomputable def c53trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x40d75e280dcd48d9035d78a03735236400000a80dc00001204578a0373523648115e280de43646000000090300010d0035e2544cd90d9000d75d88a3643648a04576228010d9000d75d88a10d106000000240c010d10000389d1b
noncomputable def c53trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0xd90d90000389d6348d90d0035e2564e43646178a044e5f10d9180000d7397e43646000035ce5f10d91800a811397e43646002a044e5f48d90d2a045e552c00043628117954b48d90d8a045e552c43646178a044e5f
noncomputable def c53trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 73987272447307) c53trrl c53trrr
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 4742341845178506) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 74080761455745) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 4 6 0xd75e28115e25d78a04578a00002a00035d78a04572a04570000d75e281100a8110035ce8a044e2a044e00000a000003000000), (unpackWindows 14 4 6 0x36436435236400436490d91836435200435248d90d90d48d10d48d00010d10d106004344000004000000), c53t⟩
theorem c53tlll_closed : every (GhostNGram.checkLocal c53M c53S 3) c53tlll.values = true := by
  decide +kernel
theorem c53tllr_closed : every (GhostNGram.checkLocal c53M c53S 3) c53tllr.values = true := by
  decide +kernel
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 3) c53tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 977515590698948472) c53tlll c53tllr (by decide +kernel) c53tlll_closed c53tllr_closed
theorem c53tlrl_closed : every (GhostNGram.checkLocal c53M c53S 3) c53tlrl.values = true := by
  decide +kernel
theorem c53tlrr_closed : every (GhostNGram.checkLocal c53M c53S 3) c53tlrr.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 3) c53tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2609030418015740985) c53tlrl c53tlrr (by decide +kernel) c53tlrl_closed c53tlrr_closed
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 3) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 73942156968961) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trll_closed : every (GhostNGram.checkLocal c53M c53S 3) c53trll.values = true := by
  decide +kernel
theorem c53trlr_closed : every (GhostNGram.checkLocal c53M c53S 3) c53trlr.values = true := by
  decide +kernel
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 3) c53trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 957253589433584966) c53trll c53trlr (by decide +kernel) c53trll_closed c53trlr_closed
theorem c53trrl_closed : every (GhostNGram.checkLocal c53M c53S 3) c53trrl.values = true := by
  decide +kernel
theorem c53trrr_closed : every (GhostNGram.checkLocal c53M c53S 3) c53trrr.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 3) c53trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 73987272447307) c53trrl c53trrr (by decide +kernel) c53trrl_closed c53trrr_closed
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 3) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 4742341845178506) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 3) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 74080761455745) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 10983113217
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc0f3f00ffc330f0000c030300c3c033f0
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f3400cd0c00400c1c030700cd
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30033c3008cc02000f8c002c3f34cfcd0ff340c02
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3c3f3303c3f0f33c0cccc33303ccccf33
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 16103113217
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd3f070c13304c0d3004ff0ffc0cf000c0c30f3c00c1
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f3ccc333cccc03fcffb03ec3fb002cf34fcd00f8033
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 17383113217
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c1f034c01f0040c1f3c0ff000c0c3033c3ff0
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330b002300bc02cf34fcdc337ccd0f37fcd
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc033c0cc33330f8cfe3f0bfc200f8ffe
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcff0fff0fc33ffccf03f30ff33f
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 21223113217
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x45c636c55011638c6cf48b20071b4d00018ab4804000000320100016ab48056430003b2522de01c636000063156905926000e36000046d569000000000600864800018000016c55a400458000201
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x96c62abc0026318aaf000918daabc0458e3679322c801da66c00246d8aaf00098c556d800246d55b600096c556d88b2000030201176c63154045e318c55000800016396430000483
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18730552405) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18c62d8c46d88c6d8c56d8ac6d51c6201c40018000), (unpackWindows 5 3 5 0x8b590c45900020000), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18730552405) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 22503113217
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc30700c10c30730013ffc03001003043ff0ccfc0f3f0cc3c000300c0c030f00cfc33ff0
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cd00f3703cdc0337300d0033730cd0ff0433c1ccf043cc1c3304ccc1cf3073fc1
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fec3cf8cf3e30cf8033ec0cf80f3e000fb3fcd30008cfcd03f370fcd0ff34c03e
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f03cff0f3f300fc3f33cfcccc33fc3cccc33303ccc033333ffb0033c0ccccf33
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0x330ccc00), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 743129537
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3fc0c3cf0f03f000c0c30f0c33f0
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ffc30073fc33f3cfc0ff0ffc
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4c3d0f073c13f040fd
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3fecff80fe3ff700200fb0fe
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 743169237
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c130043cccf300c10330ff000303f000c0c30cfc30cc
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8033c3f803e03f83fe3ff43fdcff70fd30f40fd33f7002
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 743169257
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f04c010f333cc03040cccfc0ff0c3c003030c00f00fc30cc
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330ffb3fe03fb00200fb0fecff4cfd0ff40fd00f4c3dc3f4ffd
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 743169277
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073cc30070c1c330ff003303f000c0c30cfc03cc
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8033c3f803e03f83fe3ff43fdcff70fd30f40fd33f7002
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 743169337
noncomputable def c63tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cf300fcc33f30cccc00f30000c030300ccc30f30
noncomputable def c63tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cc33fc03ff0cffc00ff030fc033f0ccfc30ff0
noncomputable def c63tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197616) c63tlll c63tllr
noncomputable def c63tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03043001cc00400c103f330fcc00f3303cc30f30cfcc
noncomputable def c63tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc1cf30433c1ccf04ccc1cc3040cc1c33043cc1
noncomputable def c63tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c63tlrl c63tlrr
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c63tll c63tlr
noncomputable def c63trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f400fdc03f430fdcc0f7333d33f043fc1cff073f3d
noncomputable def c63trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffdccff40ffdc3ff73cfdc33f4ccfd0f3f433fd
noncomputable def c63trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c63trll c63trlr
noncomputable def c63trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3ec0cf8c33e03cf8c03ecfff4c002000f8033e
noncomputable def c63trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003303ffb0ffe33ffb03fe303f8ccfe00ff8c3fe
noncomputable def c63trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c63trrl c63trrr
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c63t⟩
theorem c63tlll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlll.values = true := by
  decide +kernel
theorem c63tllr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tllr.values = true := by
  decide +kernel
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197616) c63tlll c63tllr (by decide +kernel) c63tlll_closed c63tllr_closed
theorem c63tlrl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlrl.values = true := by
  decide +kernel
theorem c63tlrr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlrr.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c63tlrl c63tlrr (by decide +kernel) c63tlrl_closed c63tlrr_closed
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trll.values = true := by
  decide +kernel
theorem c63trlr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trlr.values = true := by
  decide +kernel
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c63trll c63trlr (by decide +kernel) c63trll_closed c63trlr_closed
theorem c63trrl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trrl.values = true := by
  decide +kernel
theorem c63trrr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trrr.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c63trrl c63trrr (by decide +kernel) c63trrl_closed c63trrr_closed
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 743169377
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccccfc0ff000c0c300fc0c0c
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f04c3dc304cc13f30c0103043c1
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3023c0803e3ff700233f43fdcff4302
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f30ffb3feccf80fec3f8033
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 743169397
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c0c3033c03f0
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c01c3303cccf300c1
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b3fd3ff4cfd30f40fdc3f43fd
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccf3fe03fb0fe0ff8033
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 743169437
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1fff0c0103073fc33f3cfc0ff0ffc
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f4c3dcf04fc1ff040fd
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f83fecff803e3ff7ffdc0080fe
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 743169457
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073fc30070c1c3f0ff003f03f000c0c30cfc03fc
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8033c3f803e03f83fe3ff43fdcff70fd30f40fd33f7002
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 743169477
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff00fcc3f0cfccfc0ff000c0c300fc3ff0
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1f0040c13ff3ffc30070c1
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300200fb3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 743169537
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073fc30070c1c3f0ff003f03f000c0c30cfc03fc
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8033c3f803e03f83fe3ff43fdcff70fd30f40fd33f7002
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 743169557
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073fc30070c1c3f0ff003f03f000c0c30cfc03fc
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8033c3f803e03f83fe3ff43fdcff70fd30f40fd33f7002
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 743177217
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0fec3fb00203f70fd00f8fc10f073c1030403030c0c01c304c3d
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 3303185217
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x803d03f70fd30040c100c0c3000070c1
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c033003c0cfcf08fc2030b0c20f0803e
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 4583185217
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf00cc0cf3f083c2cf0803ec3f70c103f4c0100c0c300307002
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 5863185217
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033c03ecf08fc200cf00203f70fd030403030c0c01c3043c2
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 8423185217
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc1c3304ccc1cc30700c10c3040cc1cc004c3300c0040330000c03030c0cc000c1
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f00cf30cf8033ec0cfb0033000fb03c230f08c002003f700fd00f08c03e
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 9703185217
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd3c040c1c304c010c0400100c0c30c007301
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c03e00cc00f0f0b3c2c0080c2c308fc2
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 16103185217
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300230f40fdc3f40c100c0c3030070c1
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03303fc0fecf08fc200fb0fe
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 17383185217
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3040fdc3f7c0100c0c3030040c1
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03303fc03ecf08fc2ff08c3e
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 18663185217
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0083c2c3f4cfdf3f40c1c307c3000c0c3030040fd
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00cfc3330ff3fe3ff803e3f0bfc20ffbffe
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 21223185217
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff70fd33f4c3dcf04fc103f70c130040c1cfc003030c03f03fc03c1
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00cc3fecff80ff03f8fc200f83c23ff7002cf0b0fe
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 22503185217
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f04c3d03070c100c0c3030043c1
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0fe00cc0ff3f0803ec0083c2cf080fe
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 743193237
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c010304ccc00c0c30c033ccc
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc033c3f700200f83f3
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 743193257
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f4c0103070c13333ccc00c0c30f033001
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300cccf3000b00200fbcf3
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 743193277
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307ccc00c0c303330c01
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc033c00803ec0f83f3
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 743193377
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70c13307cc1f330c0100c0c3033300c1
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcc0330fcf3f3ccf8f3e00fb03e0cfbf3e
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 743193477
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0040c1c307cfc00c0c3033f0c01
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc033c00803ef0f83f3
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 1063049217
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133070f000c303003c0c01
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3f803e3f04c0dc00b03e
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 1063057217
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30700100c00f0c3c0c01
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb0023f04c0d000803e
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 1063065217
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303fb0fec008fc1303403e0f040c1c3070f000c00f030073c1
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 12583073217
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc030010cfc333f00ffc00cf00f3c030f0000c0c0f0cc3c33cf0
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f340fcd0fc373f0d00f37300d0cc3733c100f0433c10c037330d
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf33300cc033330ccc0cfe333f800fe30008003e303fb0033
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcfc3f3f0ccf00f3f03cf0033f00cf333ccc3f333fcc0ccf
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 1063089237
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c01030400c00c00f0c3c300c
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb002cf04fc1303403e
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 1063089257
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c10004c01030400c00c00f0c3c300c
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3300f80fec3f8002cf04fc13037002
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 1063089277
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c30400c00c00f0c3c300c
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb0023f04c0d000803e
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 1063089297
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c01030400c00c00f0c3c300c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb002cf04fc1303403e
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
