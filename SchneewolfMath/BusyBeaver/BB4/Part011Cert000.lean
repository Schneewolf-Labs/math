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
noncomputable def c31M : Machine 4 := unpackMachine4 21313833487
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3010034cfcf3f00010300c3c0000c00f0000fc
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3300fcc3ff0c80f2f03403230c8033
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 21313833547
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd00043013cf0c3cf0f3f3c3303f000303c000000c003c03cc0
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f00cc0f233c83330cc803230c80cd0c34f0d3334f32
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 21313833587
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04cfc3ff000103003c00000c00f000c3c
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0f2303403230c83f2
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 22597033207
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 22600233207
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 22603433207
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 22606633207
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 22613033207
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 22616233207
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 22619433207
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 22622633207
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200380c10037c000000c000004c0d
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 22629033207
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200f80c10037c000000c000004c0d
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 22635433207
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200f80c10037c000000c000004c0d
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 22648233207
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200f80c10037c000000c000004c0d
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 22654633207
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3200f800d303403200040c10000c00f0003c1
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f300fc0ff3ff803303f8cfe0ff80f3
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 23873833247
noncomputable def c46tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4f00cfc030300c0000030003c003300c
noncomputable def c46tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cb300d000cb000d30007c00100034300d
noncomputable def c46tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c46tll c46tlr
noncomputable def c46trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c830f2cc3c8c0f2cc0c800f2c03cbc0f2
noncomputable def c46trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ff003f300ffc033000cf0033300cc003f
noncomputable def c46tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c46trl c46trr
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c46t⟩
theorem c46tll_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tll.values = true := by
  decide +kernel
theorem c46tlr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlr.values = true := by
  decide +kernel
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c46tll c46tlr (by decide +kernel) c46tll_closed c46tlr_closed
theorem c46trl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trl.values = true := by
  decide +kernel
theorem c46trr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trr.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c46trl c46trr (by decide +kernel) c46trl_closed c46trr_closed
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 23873833287
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8303200034300dcc034f00cfc030f0000000030000c0300001
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fcc033f00cc003f3c3cbf0f2003c830f2cc3c80033
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 23873833327
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc32303403203c8c0c0007c000000c00003000d
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 23873833347
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c003030c0d
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 23873833387
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c003030c0d
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 23873833427
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c0030f0c0d
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 23873833527
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc03f0cfc0ff03c00000c00f000c3c
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c83f200cc0320c0400d3034c32
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 23873833547
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x34c0dfcf3c3c3cf0001f303f003303c000000c003c00c3c
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc03303c8cf20cccc320cc8ccd3c340cd00c8f32
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 23873833587
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34ffc0004c3c0000c00f000cfc
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3f200c8c3203c8033
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 25160233207
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x34c001f000400010000030003c0030001
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b30320c03b00320c037300d000c83032
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc00f3c03ccc033fc0380033c00cfc033
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ff003f300fff0f30c3cf30f33c3cc003f
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 25163433207
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323037c0d00cb0010037c000000c00000700d
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce3f38ccef3383cef0380ce003b00e303b0ce
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcc0f3c3ccc3300cf033f0cccf3
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffc0fcc3ff0fccff
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 25166633207
noncomputable def c57tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3037c0d00070010000c00f00000d
noncomputable def c57tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cffce00cf033333bccef0c8c0ef038fce
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c57tll c57tlr
noncomputable def c57trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff3ffcc03ff3cc3f303cf0f333cf3f3
noncomputable def c57trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tll.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlr.values = true := by
  decide +kernel
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trl.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trr.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 25176233207
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f30c8c0e00cc00d3037c000000c000004032
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 25179433207
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc0e30c800e00cc00d3037c000000c000004032
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 25189033207
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f30c8c3e00cc00d3037c000000c000004032
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 25192233207
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6800894500000008804002000292d3edc000a4b40d88000408000000004000458000100db9600004036d88000408
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a000a328002000058a3edc000168807ddf18c5501f60021d2407da257c5501f72be315407de318c55
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1079781656901) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4af5b9f00017adce0c00062b738300000149a4c003e315dde000e044b778003caf5dde000f7c577780002257383
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf8c62bbc003caf8aef000f7c62bbc07d80526bb00018c56e7c0000112bb701f6044aedc003a257aef
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99703711) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1079781632202) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18c62f8c4af844af8c56f8acaf5022400200010000), (unpackWindows 7 3 5 0x3ecfb71f6d001a001c0020000), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1079781656901) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99703711) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1079781632202) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 25195433207
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbcfe30f8c32f0cbc3ef03400d3037c000000c000004032
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f3fff80330fcfc3f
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
noncomputable def c63M : Machine 4 := unpackMachine4 25198633207
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ffbc3200c8c3230f800d3037c000000c000007c0d
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3f0cc0f300fc0ff
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1025833227
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc300f00030030000030003003300
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0070cc0004f0c0030c0c0c300cc
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3264) c64tll c64tlr
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc033c0cc0f20ccb332c3c80320c3730d0034301cc04f01c037032
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3264) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1025833247
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0303c0c0c30330c00c03000c0c03003c000000030000cc00c0c0
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3010cc04cc0100c0703010000700010033300cc30330c001
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc32c30c8c30d000cb0032c3034030d00037000d03037030d
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33cf0cc0c33c30cccc33000cf0033003cb00f2303c8c033
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0x330ccc00), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 1029033267
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3301c004301c330f0c033000133000c0c3003000000c003c00c0c
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300cf03300380f2c3c830e0cc8032c0c830d003700dcc37332
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 1032233267
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300cf03300380f2c3c830e0cc8032c0c830d003700dcc37332
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1035433267
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330c3b0f20038033cccb0320ccb30dc03430d00c80f2
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 1038633267
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc000e000ccc032300340032003c803010033000010030000000c00330000c030000d
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 1045033267
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc04c010c0400103330ccc004c0cc300cc03c00000c000c000300f0c
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300cf03300380f2c3c830e0cc8032c0c830d003700dcc37332
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 1048233267
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330c3b0f20038033cccb0320ccb30dc03430d00c80f2
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1051433267
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330c3b0f20038033cccb0320ccb30dc03430d00c80f2
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1054633267
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330c3b0f20038033cccb0320ccb30dc03430d00c80f2
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1061033267
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330cfb0f200f8033cccb0320ccb30dc03430d00c80f2
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 1064233267
noncomputable def c75tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30cc030300c00000c003c030c0
noncomputable def c75tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33073013c04c01c330001c004301
noncomputable def c75tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c75tll c75tlr
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc033c0cc33e00fb03eccf80f20ccb33200cb00d0c3730dc0cb0f2
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c75t⟩
theorem c75tll_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tll.values = true := by
  decide +kernel
theorem c75tlr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tlr.values = true := by
  decide +kernel
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c75tll c75tlr (by decide +kernel) c75tll_closed c75tlr_closed
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1070633267
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc003e000ccc032300340032003c803010033000010030000000c00330000c030000d
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1077033267
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330cfb0f200f8033cccb0320ccb30dc03430d00c80f2
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1080233267
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3073013c07001c3300010c04f0c3300c0c03000003000f00c3000cc
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300cf03300f80f2c3c833e0cc8032c0c830d003700dcc37332
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 1083433267
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf010c0730100040ccc33300130330c03300f000000c000300f0c
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc330cfb0f200f8033cccb0320ccb30dc03430d00c80f2
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 1086633267
noncomputable def c80tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c300cccf00fc030330c03300f000000c0003003c0
noncomputable def c80tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03430dcc04f010034001c0073cc33303cc3f30301
noncomputable def c80tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c80tll c80tlr
noncomputable def c80trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfb33ecfc803ec0f80f2c3c833200cb032ccc83f2
noncomputable def c80trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3c3cccf30fcf03330cf3fec3f83fe00cc0f3
noncomputable def c80tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c80trl c80trr
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c80t⟩
theorem c80tll_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tll.values = true := by
  decide +kernel
theorem c80tlr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tlr.values = true := by
  decide +kernel
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c80tll c80tlr (by decide +kernel) c80tll_closed c80tlr_closed
theorem c80trl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80trl.values = true := by
  decide +kernel
theorem c80trr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80trr.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c80trl c80trr (by decide +kernel) c80trl_closed c80trr_closed
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 1025833287
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30000c00c30033000000030000f0003f00
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x34000100c04330c0ff00300c0f0303f0c
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c81tll c81tlr
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccccf330fcccf33330ccc333303ccc033033c80033030c8030d03c340032003c80c33
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 1064233367
noncomputable def c82tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003300ccc003c00000003000cc0033c00
noncomputable def c82tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0430010f00400cccc300300c0f0300001
noncomputable def c82tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c82tll c82tlr
noncomputable def c82trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c80032300c8030d300340c0d33034c30d
noncomputable def c82trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3033030cc003e00cc8c332003c80033
noncomputable def c82tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c82trl c82trr
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c82t⟩
theorem c82tll_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tll.values = true := by
  decide +kernel
theorem c82tlr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tlr.values = true := by
  decide +kernel
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c82tll c82tlr (by decide +kernel) c82tll_closed c82tlr_closed
theorem c82trl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82trl.values = true := by
  decide +kernel
theorem c82trr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82trr.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c82trl c82trr (by decide +kernel) c82trl_closed c82trr_closed
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 3585833387
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c00d00c80f230300010000c000300301
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 16385833387
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30cc030300c00000c003c030c0
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x373013c04c01c330001c004301
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c84tll c84tlr
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcf3300fc333c0ccc33cccf0f2ccc80f2c0c830dcc340320cc8033
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 3585833427
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c0320034c0d03c8c3c0007c000000c000300301
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 11265833427
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c0320034c0d03c8c3c0007c000000c000300301
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 16385833427
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc003030c03300f000000c00f003f00
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc04c010c040013cf00fcc3f3001
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8f0d00c830d003700d303730d
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fc033ccc80f2c3cb033
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 24065833427
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0320034c0d03c8c3c0007c000000c000300301
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 2305833447
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3010003430010c3f000013c00400c00c0f0300000000c000cc00000fc
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c300f000cc30333c0ccc032f00c8f00df0034300d000c800f2
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fc300), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 3585833447
noncomputable def c90tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030030c00030300c0303033c000cc0330000000030000f0033300
noncomputable def c90tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fccc3f300fc303f3c0fc0f0f33c3c3c300303ccc0f000fc
noncomputable def c90tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209088) c90tlll c90tllr
noncomputable def c90tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc301f0c04fc0100c070301030070c01c0004c0013c004cc01
noncomputable def c90tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0dc3034300dcc034f00dc0034c00dccc04f30100037c00d
noncomputable def c90tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c90tlrl c90tlrr
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c90tll c90tlr
noncomputable def c90trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330d000c8c30df0c34330d3f034030df30343c0dcf037030d
noncomputable def c90trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f2f03cbc332003cb00f2f30c80332f00c80c32c30cb0332
noncomputable def c90trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c90trll c90trlr
noncomputable def c90trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc330f0cc0c33c30cccc330c0cf3033c00ccc033f00ccf033
noncomputable def c90trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0ff303f300f0303f0c0f3003fc00f3f0cc000fc003c300f
noncomputable def c90trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c90trrl c90trrr
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 7 3 2 0xfcc3f0cc00), c90t⟩
theorem c90tlll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlll.values = true := by
  decide +kernel
theorem c90tllr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tllr.values = true := by
  decide +kernel
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209088) c90tlll c90tllr (by decide +kernel) c90tlll_closed c90tllr_closed
theorem c90tlrl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlrl.values = true := by
  decide +kernel
theorem c90tlrr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlrr.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c90tlrl c90tlrr (by decide +kernel) c90tlrl_closed c90tlrr_closed
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trll.values = true := by
  decide +kernel
theorem c90trlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trlr.values = true := by
  decide +kernel
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c90trll c90trlr (by decide +kernel) c90trll_closed c90trlr_closed
theorem c90trrl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trrl.values = true := by
  decide +kernel
theorem c90trrr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trrr.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c90trrl c90trrr (by decide +kernel) c90trrl_closed c90trrr_closed
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 4865833447
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x34c00d00004f00100c04303c003f330000000030000030030fc
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c03c00330c0ccf033300cbc0320c034f00d000c800f2
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fc300), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 6145833447
noncomputable def c92tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c00c0f333000030030c00f0033c00000003000cc0003300
noncomputable def c92tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x34fc0100c04f301cc3f000010f0f33c3c0c3f0f001
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c92tll c92tlr
noncomputable def c92trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30c80032f00c80c323f034030d3c0340c0df3037c30d
noncomputable def c92trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03ccc333f0cc300f300ccf033003cbc0f2000cc0c33
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c92t⟩
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tll.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tlr.values = true := by
  decide +kernel
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trl.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trr.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 8705833447
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3010003430010c3f000013c004003c0c0f330000000030000030000fc
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c300f000cc30333c0ccc032f00c8f00df0034300d000c800f2
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fc300), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 9985833447
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3010c3f000013c00400c0000003000cc000303c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c00333c0cfc032f0034f00d000c800f2
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 12545833447
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3010c3f000013c00400c0000003000cc000303c
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f000ccf0330003fc032f0034f00d000c800f2
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 15105833447
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0430fc00004f0013c00000c0000003000cc000303c
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc00333c0cc003f000cbc032f0034300d3c03400f2
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 16385833447
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3010c3f000013c00400c0000003000cc000303c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc00333c0cfc032f0034f00d000c800f2
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 17665833447
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0430fc00004f001fc00000c0000003000cc000303c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f003c800333c0cfc032f0034f00d000c8f032
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 18945833447
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3010c3f000013c00400c0000003000cc000303c
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc00333c0cfc032f0034f00d000c800f2
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 21505833447
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0430fc00004f00100300303c000003000cc00000fc
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc00333c0cc003f000cbc032f0034300d3c03400f2
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 25345833447
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8748050b350008000a074f57000281d000106888040438a0d4d4000000088040004da2201010f65cead00002e6d100010e0142ad2ae3800010000000000400043800010000002834400043e173ab4
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x43e1785d721ea0141aec043d9785d70008bc2e67c000617369300090b2e67c0438a165a700000141a4c0020a0d38a0008b9b4e28002000038a21eb0b2f13487aaf0bc4d3d5c0000e280005973693
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 582639167297) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc2f165e050b6173b2e601417368a0d5e170b2c0010000), (unpackWindows 5 3 5 0x10f53d5c021c0020000), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 582639167297) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
