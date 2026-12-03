import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c0M : Machine 4 := unpackMachine4 1025793247
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0f2c3cb00d3c0400d00c83010007001c30000030000c03033301
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 1025793267
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c0070c00000c000300c0c
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f2c3c80323c0400dc037032
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 3585793287
noncomputable def c2tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc0f033c030330c00000c000300cc0
noncomputable def c2tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3400dc03730100070010c04f01
noncomputable def c2tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2tll c2tlr
noncomputable def c2trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f2cfc80f203343cd00cb0f2
noncomputable def c2trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f03cc3f3003c0cf
noncomputable def c2tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2trl c2trr
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2tll_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tll.values = true := by
  decide +kernel
theorem c2tlr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tlr.values = true := by
  decide +kernel
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2tll c2tlr (by decide +kernel) c2tll_closed c2tlr_closed
theorem c2trl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2trl.values = true := by
  decide +kernel
theorem c2trr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2trr.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2trl c2trr (by decide +kernel) c2trl_closed c2trr_closed
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 4865793287
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf01c0c04c301c000430cc000040301c0f0030c000f0000c0000003000c0300300c
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f300cc00f3c0fcb00f200fc80033c00cb030d000cb000d33c04000d00c3400f2
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200449) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200449) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 16385793287
noncomputable def c4tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc0f033c030330c00000c000300cc0
noncomputable def c4tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034f01003430100070013007301
noncomputable def c4tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4tll c4tlr
noncomputable def c4trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb03203c8fcd0c3730d3334032
noncomputable def c4trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc0f3cfc8033c0cc3f3
noncomputable def c4tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4trl c4trr
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tll_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tll.values = true := by
  decide +kernel
theorem c4tlr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tlr.values = true := by
  decide +kernel
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4tll c4tlr (by decide +kernel) c4tll_closed c4tlr_closed
theorem c4trl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trl.values = true := by
  decide +kernel
theorem c4trr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trr.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4trl c4trr (by decide +kernel) c4trl_closed c4trr_closed
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 17665793287
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0100c040f01cc330300c0c330000100f0030c0cc300f00000000300000300c3c0
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f003cf00f3000cc03f230fc8c033cc0c8c30d000cb300d00034300d00c3400f2
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212737) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212737) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 1032193367
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc00d00c80f230300010000c000300301
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 1064193367
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc070013004301c300c0c0000c000300001
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c803ec0fb032003700d00c80f2
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 3585793387
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c00d00c80f230300010000c000300301
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 16385793387
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc070013004301c300c0c0000c000300001
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc3c803300ff032003700d00c80f2
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1025793447
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3010007001f0070c00000c000300c3c
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c0c80f2c3cb00d3c07f010034032
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1032193467
noncomputable def c11tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x41790000d950cc1790000d9505e6cb001ad9380020b001ad9385e60b001ad938000040000d9500020b001adcb45e6cb00000ca40020b00000cb4b2f2700000100000000000010082f27000001000008b000001005e60b001adcb4
noncomputable def c11tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x82f36035b2a2d82f3c00000d3500010035b2a2dcd97900002a1d0000400002a2d82f30035b2a2d0417900002a1d000000000220100000001b281182f36035ad95000010035ad95082f30035ad95082f3c00009968cc17900002a1d
noncomputable def c11tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3616813434853712) c11tll c11tlr
noncomputable def c11trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x41790000de36cc1790000de36cd97900000382cc17900132b710417900000382000040000058a5e6cb001b27650020b001b27655e60b001b2765041796b5b2859041796b5b2841cc1796b5b2841cc1796b5b28590417900132b71
noncomputable def c11trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x5e614001ad6cb5e6d4001ad6cbcd96e0000d6cb0416e0000d6cbcc16e0000d6cb00214001ad6cb000940000068b82f340000068b82f30035ad5ca000100000d5ca00010035ad5ca5e79a00000483b2f340000068b
noncomputable def c11tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2303708788463050) c11trl c11trr
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1801136193) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x35ad001ad0000d0000900000), (unpackWindows 12 4 5 0x82f3ccd979cc1790417982f3682f30000105e6cb5e60b0020b0000400000), c11t⟩
theorem c11tll_closed : every (GhostNGram.checkLocal c11M c11S 3) c11tll.values = true := by
  decide +kernel
theorem c11tlr_closed : every (GhostNGram.checkLocal c11M c11S 3) c11tlr.values = true := by
  decide +kernel
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 3) c11tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3616813434853712) c11tll c11tlr (by decide +kernel) c11tll_closed c11tlr_closed
theorem c11trl_closed : every (GhostNGram.checkLocal c11M c11S 3) c11trl.values = true := by
  decide +kernel
theorem c11trr_closed : every (GhostNGram.checkLocal c11M c11S 3) c11trr.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 3) c11tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2303708788463050) c11trl c11trr (by decide +kernel) c11trl_closed c11trr_closed
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 3) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1801136193) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 3585793487
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc07cfc0007001c300c3c0000c000300cfc
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f0f200cfc33c0340323c07f0100340f2
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 4865793487
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc07cfc0007001c300c3c0000c000300cfc
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f0f200cfc3300cb032fc0400dc0340f2
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 16385793487
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c010c07cfc0007001c300c3c0000c000300cfc
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fc0f2c3c8033c0340323c07f010037032
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 2305793547
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f033403203c80010c040c00000c0030f000d
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 3585793547
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f033403203c80010c040c00000c0030f000d
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 4865793547
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f033403203c80010c040c00000c0030f000d
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 16385793547
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc070013004301c300c3c0000c000300001
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c3c8033c334032003700d0337032
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 1032193567
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce00cc00d00c80f230f00010000c000300301
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 3585793587
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c00d00c80f230f00010000c000300301
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 16385793587
noncomputable def c21tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0f033c030f30c00000c000300cc0
noncomputable def c21tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3c0400dc03430100070013007301
noncomputable def c21tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c21tll c21tlr
noncomputable def c21trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc8032cc34ccd3f37032
noncomputable def c21trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fc0cc0f30fcc0ff
noncomputable def c21tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c21trl c21trr
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tll_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tll.values = true := by
  decide +kernel
theorem c21tlr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tlr.values = true := by
  decide +kernel
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c21tll c21tlr (by decide +kernel) c21tll_closed c21tlr_closed
theorem c21trl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21trl.values = true := by
  decide +kernel
theorem c21trr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21trr.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c21trl c21trr (by decide +kernel) c21trl_closed c21trr_closed
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 1140993247
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c070c00000c000300c0c
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303cb0f200fb00d03070c10034032
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 1140993447
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33013c07001f004301c300c3c0000c000300001
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0f2c3c803ec03403203070c10037032
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 1179393487
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc32003c80c0d00004000d000c8303c0ccf033000000030000fc003f3c
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfccfff300ccc0f333c3cc3fce000cc30ce00c380f0e0cf38f033
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 769833207
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3300cc032c0cb0330034c01f0040010000c00c00700d
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 8513833207
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c8033000400d0000c00f000c0d
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 11073833207
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c8033000400d0000c00f000c0d
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 21313833247
noncomputable def c28tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c00cc00f300003003c000000030003c000fc00
noncomputable def c28tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf033300c0f033f0c00c30330c03c300300c
noncomputable def c28tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49344) c28tlll c28tllr
noncomputable def c28tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc301330040301c0c070001c0330c0cc00004c001
noncomputable def c28tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0340c0dc3034300dccc04000dc0037300d
noncomputable def c28tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c28tlrl c28tlrr
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c28tll c28tlr
noncomputable def c28trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30323cc340032c00c8330d00c37030d30c37330d
noncomputable def c28trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc83332ccccb3c32030cb0c320f0cb0332
noncomputable def c28trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c28trll c28trlr
noncomputable def c28trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33030cf0c33330cf0033c03c8c0f2000ccc033
noncomputable def c28trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0fccc3f0f0fc0c3f000ff003f300ff0c3f
noncomputable def c28trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c28trrl c28trrr
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211981) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 6 3 2 0x3f30ccc00), c28t⟩
theorem c28tlll_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tlll.values = true := by
  decide +kernel
theorem c28tllr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tllr.values = true := by
  decide +kernel
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49344) c28tlll c28tllr (by decide +kernel) c28tlll_closed c28tllr_closed
theorem c28tlrl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tlrl.values = true := by
  decide +kernel
theorem c28tlrr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tlrr.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c28tlrl c28tlrr (by decide +kernel) c28tlrl_closed c28tlrr_closed
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trll_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trll.values = true := by
  decide +kernel
theorem c28trlr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trlr.values = true := by
  decide +kernel
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c28trll c28trlr (by decide +kernel) c28trll_closed c28trlr_closed
theorem c28trrl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trrl.values = true := by
  decide +kernel
theorem c28trrr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trrr.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c28trrl c28trrr (by decide +kernel) c28trrl_closed c28trrr_closed
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211981) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 21313833287
noncomputable def c29tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0300f30000300c0c00f000fc000000030003c0003300
noncomputable def c29tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303c0ccf030fc0c0c033300ccc300f0c0fc300f00c
noncomputable def c29tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c29tlll c29tllr
noncomputable def c29tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0403010cc0733013c333f0ccf033030cccc3300001
noncomputable def c29tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30dcf034030d30c340c0d00034300dcc0343c0d
noncomputable def c29tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258817) c29tlrl c29tlrr
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c29tll c29tlr
noncomputable def c29trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc80c320f0cb3c32000c83032ccc34f30dfcc373032
noncomputable def c29trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c033cc3c80033300ccc0f23cccbf332003cbc0f2
noncomputable def c29trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c29trll c29trlr
noncomputable def c29trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00fcc333f0ccc003fcf0ccfc33330cfcc330f0cffc33
noncomputable def c29trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3f0f0ff3c3f3f0fccc3ff00fc0c3fc30ffcc3f
noncomputable def c29trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c29trrl c29trrr
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c29t⟩
theorem c29tlll_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tlll.values = true := by
  decide +kernel
theorem c29tllr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tllr.values = true := by
  decide +kernel
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c29tlll c29tllr (by decide +kernel) c29tlll_closed c29tllr_closed
theorem c29tlrl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tlrl.values = true := by
  decide +kernel
theorem c29tlrr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tlrr.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258817) c29tlrl c29tlrr (by decide +kernel) c29tlrl_closed c29tlrr_closed
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trll_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trll.values = true := by
  decide +kernel
theorem c29trlr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trlr.values = true := by
  decide +kernel
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c29trll c29trlr (by decide +kernel) c29trll_closed c29trlr_closed
theorem c29trrl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trrl.values = true := by
  decide +kernel
theorem c29trrr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trrr.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c29trrl c29trrr (by decide +kernel) c29trrl_closed c29trrr_closed
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 21313833447
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xd3c0040301fc3f030fc3c3f000010c0f3f0000030330000000030003c00000fc
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f0c0fcf03ffc0cc00333c0cc003ffc0cbc0320c0cbf00d0c034f00d000c800f2
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
