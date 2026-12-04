import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part032
noncomputable def c0M : Machine 4 := unpackMachine4 85443207
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0300c800e0004000c000c01
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 88643207
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0300c800e0004000c000c01
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 95043207
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c00e000cc0100030000004032
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 101491207
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03003403200f800100030003000c01
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 101515207
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03200f80030004c010003000300000d
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 101571207
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c03e300c03d0c04f0100c800103030c0cc00000c000c003c00c01
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 101579267
noncomputable def c6tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x254b8002868002e00221a00790110a643f640442993bd90110a6401e40142990fd90050a64000000004028b6000010001e40001023bd90050a64
noncomputable def c6tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x110e08f2a0050cddeca801433740000110cdd01e42865d44fd90a19751000088648065458002d31000e0023527bd90a19751
noncomputable def c6tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c6tll c6tlr
noncomputable def c6trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfdec32eecaef7b0cbbb2bb2a00085c2000f0cbbb2807ec32eeca3ca8000970bb2a00025c20000046ae78f2a005abaeeca8016aeb8f2a00085c2
noncomputable def c6trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7a88664efbde8a1993b01fa88664ecfdea21993b9516000188c07e8a1993b000e000a44c0038a19913000e886644cfde8a1993b
noncomputable def c6tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2561276904971) c6trl c6trr
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70402946) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x886450c811000a000200010000), (unpackWindows 11 3 5 0x1def4fde80fdeca87953bd91fb201e52a2c0038000), c6t⟩
theorem c6tll_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tll.values = true := by
  decide +kernel
theorem c6tlr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tlr.values = true := by
  decide +kernel
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c6tll c6tlr (by decide +kernel) c6tll_closed c6tlr_closed
theorem c6trl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trl.values = true := by
  decide +kernel
theorem c6trr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trr.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2561276904971) c6trl c6trr (by decide +kernel) c6trl_closed c6trr_closed
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70402946) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 101579287
noncomputable def c7tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15253aee95c8494ebba5714d8010e95c8494043a570078010e95c8360043a5714d8000042083600001081525000042000000000400078000040884940001081525010e95c
noncomputable def c7tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24aaddd77603c2b775dd81b0aa1d776092aa875dd80f0aa1d7760002b775dd80f0a80087606c2a0021d8000a80087605360ebba5720d83aee95c92aa0021d8000aa1d7760
noncomputable def c7tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32274049372) c7tlll c7tllr
noncomputable def c7tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b095dd7c29000e00231064a95dd7c293c24875f0a5b0921d7c293c25775f0a4f090008c296c2400230a40005dd72010000000880400021d720192a400230a64a921d7c29
noncomputable def c7tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x43af55525010ebd5929b775f104f06ddd7c416c1b775f104f06a1d7c416c1a875f104003a1d7c413c1a0023105b068008c41929a875f104003ddd7c41
noncomputable def c7tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2518595701825) c7tlrl c7tlrr
noncomputable def c7tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1858342844256) c7tll c7tlr
noncomputable def c7trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x118a9e0000ebe2a7800000443825360ebbaf560d83aeebd50000eb90e095253aeebd58494ebbaf560d8010ebd501e0043af554d8010ebd50000ebbaf540783aeebd5
noncomputable def c7trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7801186ca53600461b2952501186ca5360ebe2ada0d83af8ab684940461b295253af8ab68494ebe2ad94d80118ab684940462ad80780118ab683600462ad80783af8ab6
noncomputable def c7trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453042272950) c7trll c7trlr
noncomputable def c7trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24a921d753b3c24875d4ecf09000853b000f775e04e4a9000853b6c2400214ee0d83af86ca000e000a04c0783af86ca5494ebe1b2a1253af86ca5360ebe1b28003a1d7813
noncomputable def c7trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c1b775e18db06ddd78633c1a875e18db06a1d7863929b775e18cf0680088636c1a002218db095dd753b92a5775d4ecf095dd753b929a002218e4a6a1d7863
noncomputable def c7trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1857877275963) c7trrl c7trrr
noncomputable def c7tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257006462666) c7trl c7trr
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2277675953109) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1775d0ebbaee021c00200010000), (unpackWindows 13 3 5 0x36123c25254a0d829b001e0d834f06c94d8494a9280038000), c7t⟩
theorem c7tlll_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tlll.values = true := by
  decide +kernel
theorem c7tllr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tllr.values = true := by
  decide +kernel
theorem c7tll_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32274049372) c7tlll c7tllr (by decide +kernel) c7tlll_closed c7tllr_closed
theorem c7tlrl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tlrl.values = true := by
  decide +kernel
theorem c7tlrr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tlrr.values = true := by
  decide +kernel
theorem c7tlr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2518595701825) c7tlrl c7tlrr (by decide +kernel) c7tlrl_closed c7tlrr_closed
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1858342844256) c7tll c7tlr (by decide +kernel) c7tll_closed c7tlr_closed
theorem c7trll_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trll.values = true := by
  decide +kernel
theorem c7trlr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trlr.values = true := by
  decide +kernel
theorem c7trl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453042272950) c7trll c7trlr (by decide +kernel) c7trll_closed c7trlr_closed
theorem c7trrl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trrl.values = true := by
  decide +kernel
theorem c7trrr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trrr.values = true := by
  decide +kernel
theorem c7trr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1857877275963) c7trrl c7trrr (by decide +kernel) c7trrl_closed c7trrr_closed
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257006462666) c7trl c7trr (by decide +kernel) c7trl_closed c7trr_closed
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2277675953109) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 101579487
noncomputable def c8tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30330c00f303300000000c0000c00030c0
noncomputable def c8tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330430c1cc307300130cf000010c00400c1
noncomputable def c8tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49212) c8tll c8tlr
noncomputable def c8trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf8003200cc8033dcf304003d300f4c33d
noncomputable def c8trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30f30c30f30f300300cf8c33e0c00c30c3
noncomputable def c8tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c8trl c8trr
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c8t⟩
theorem c8tll_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tll.values = true := by
  decide +kernel
theorem c8tlr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tlr.values = true := by
  decide +kernel
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49212) c8tll c8tlr (by decide +kernel) c8tll_closed c8tlr_closed
theorem c8trl_closed : every (GhostNGram.checkLocal c8M c8S 2) c8trl.values = true := by
  decide +kernel
theorem c8trr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8trr.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c8trl c8trr (by decide +kernel) c8trl_closed c8trr_closed
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1381587207
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c03203c803e0004c010003000300003d
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 3941587207
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00cbc03d000f4c03d000c800010c004300000000c000cc0033001
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03ff00f0c00f30030c03c003e300f8f0f20c3cb30f2fc3cbc03e
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 9061587207
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c03203c803e0004c010003000300003d
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 10341587207
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c03203c803e0004c010003000300003d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 11621587207
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c00303c803e300cc0100f4c0000030000004032
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 21861587207
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc03e03c83f2300c3fd00f40fd0004000c000c003004032
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 101595227
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e003000100030003000c01
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 101595247
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e003000100030003000c01
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 101595267
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e003000100030003000c01
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 101595287
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300c803e000c0013004c000003000003003d
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 101595327
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e003000100030003000c01
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 101595347
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e003000100030003000c01
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 101595367
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e003000100030003000c01
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 101595387
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300c803e000c0013004c000003000003003d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 101595427
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 101595447
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 101595487
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 101595527
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c03030c000f330000030003000f00
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300f8c033c0c03d30043013c04032
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 101595547
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x1300433c00f303cccf0f00c300c000003000cc00cc0
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc30cf8c033c0c0320cc803d0304cc10cf403e
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 101595587
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 117443207
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc033c0c0320c04f0100fb0c0000730000030000300c01
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 120715227
noncomputable def c30tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30033003cc00c0c03c000000030000300030c00
noncomputable def c30tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc013000430013c004cc0c00300c0c0300300001
noncomputable def c30tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246528) c30tll c30tlr
noncomputable def c30trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332000c83032030c800c13f00403010cc0400cd
noncomputable def c30trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c33f00c03030cc0cf0030c0f80c3e0c00c3c03
noncomputable def c30tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c30trl c30trr
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c30t⟩
theorem c30tll_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tll.values = true := by
  decide +kernel
theorem c30tlr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tlr.values = true := by
  decide +kernel
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246528) c30tll c30tlr (by decide +kernel) c30tll_closed c30tlr_closed
theorem c30trl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30trl.values = true := by
  decide +kernel
theorem c30trr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30trr.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c30trl c30trr (by decide +kernel) c30trl_closed c30trr_closed
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 120795227
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30013c00400cc00004c001f0000000c00003000030000c00c
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c30033c00c30c300cc8003e003f400320c0c8303e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 120643247
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc1033070cc10c30400c1c030730c10c0040001c0004c00c00000c00030c333001
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30f3cc30c30c3003cc00f30c300cf8003e300f80332000c8c03230cc8c33e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 120643267
noncomputable def c33tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x88040780116a4c3e60045a9333980116a4c01e0015a930f980056a4c000000004028f5000010001e000010233980056a4c
noncomputable def c33tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf0a00569be00000110e080005a643820000045a678f980ad3651851e000aca40038008b4101e02b4d9473980ad3651
noncomputable def c33tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36516353) c33tll c33tlr
noncomputable def c33trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2147800050bcc280009f68f0a00087dacc280021f6b39cda6ccc2000f69b330807cda6ccc23e7369b3308f0a00027da
noncomputable def c33trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339ca2d3833ce722b4e0cc07ca2d38333e728b4e0cc07c8ad3833000e2b4e04c003a2d3813851e000148cf9c8ad3833
noncomputable def c33tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534355) c33trl c33trr
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3507378022846) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x45802b22d315a600200010000), (unpackWindows 11 3 5 0x19ce4f9c80f9cc2878533981f3001e10a3c0038000), c33t⟩
theorem c33tll_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tll.values = true := by
  decide +kernel
theorem c33tlr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tlr.values = true := by
  decide +kernel
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36516353) c33tll c33tlr (by decide +kernel) c33tll_closed c33tlr_closed
theorem c33trl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33trl.values = true := by
  decide +kernel
theorem c33trr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33trr.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534355) c33trl c33trr (by decide +kernel) c33trl_closed c33trr_closed
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3507378022846) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 120643287
noncomputable def c34tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d927ca0f18b6011283c6418044a0f1906000042000000000400076000040862d80001080076011283c
noncomputable def c34tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x831600224c4ec580089315b1600224c40003e4f201641927ca0f000000022010000893c8040038008931
noncomputable def c34tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698200234044) c34tlll c34tllr
noncomputable def c34tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b20893e4c60c5a24f9313b20893e4c4ec5a24f9315b2000224c60c80008931000e893e4c56c5a24f931
noncomputable def c34tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x110e096c83e4f9318320f93e4c60c5be4f931000ef93e4c4ec5be4f9315b16f93e4c4ec83e4f931
noncomputable def c34tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252746324273) c34tlrl c34tlrr
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015759800625) c34tll c34tlr
noncomputable def c34trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x641927c9eb807649f27ae62d927c9eb98b601127ae00000449e7800049f279e01d80449eb990601127ae
noncomputable def c34trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef93d84c0038002613000e893d84d8b649f25c262d8044970990601125c201d927c970990649f25c2
noncomputable def c34trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31676507586) c34trll c34trlr
noncomputable def c34trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8316893d92cec5a24f64b5b16893d92d6c8000864b5b16002192e0c5800864b3b20002192e0c8000864b
noncomputable def c34trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8320f93d92cec83e4f64b5b20f93d92d6c5be4f64b5b20893d92e0c8224f64b3b16f93d92e0c5be4f64b
noncomputable def c34trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015795742283) c34trrl c34trrr
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015088711243) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77480834) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x127c80893e4f449e00200010000), (unpackWindows 11 3 5 0x106416c81d906418c5b0076418b5b16762c0038000), c34t⟩
theorem c34tlll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlll.values = true := by
  decide +kernel
theorem c34tllr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tllr.values = true := by
  decide +kernel
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698200234044) c34tlll c34tllr (by decide +kernel) c34tlll_closed c34tllr_closed
theorem c34tlrl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlrl.values = true := by
  decide +kernel
theorem c34tlrr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlrr.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252746324273) c34tlrl c34tlrr (by decide +kernel) c34tlrl_closed c34tlrr_closed
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015759800625) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trll.values = true := by
  decide +kernel
theorem c34trlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trlr.values = true := by
  decide +kernel
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31676507586) c34trll c34trlr (by decide +kernel) c34trll_closed c34trlr_closed
theorem c34trrl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trrl.values = true := by
  decide +kernel
theorem c34trrr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trrr.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015795742283) c34trrl c34trrr (by decide +kernel) c34trrl_closed c34trrr_closed
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015088711243) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77480834) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 120667327
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c332003403200f80013004c000003000c0300c1
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 120675327
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc300f80320cc800303040013004c000003000c03000d
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 120715327
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc300f80320cc800303040013004c000003000c03000d
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 120747327
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df0040c100f700c0004c000003000f000c01
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccc330fbc3e300fc320cc803233f7cfd30c803e
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 120755327
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c33200f403200f80013004c000003000c0300c1
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 120795327
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3300c0c30cc803d00c803e300700c0004c00000300000300c1
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 120643347
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330c0320cc803e0004c010003000c0300c1
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 120715367
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c300f0c00cc0000000c000f0003cc00
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc043c013f004300130030cc0c00004f001
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49344) c42tll c42tlr
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc30c03030cc0c3c030c00cf0033f00c303e00cc8003e0c0c800c1003340032030c80c3e
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49344) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 120795367
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10000430013c004c00c00000c000f000000cc
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30c00cf0030c30c003e000c8303200cc8303e
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 120643387
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330c0320cc803e0004c010003000c0300c1
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 120667427
noncomputable def c45tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xecb2000a1a0f2c80088683f64046b373bd9011acdc3cb2000a1a0fd9005acdcef64016b370079000040800000000401cb6000010001e4016b370079011acdc
noncomputable def c45tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e40441d94fd9011076501e40141d94fd90050765ef640141d94fd90b57a39ef642d5e8e64e58002d3100000008804000235720101e42d5e8e40038008d49
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4066394540136) c45tll c45tlr
noncomputable def c45trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1fbabd3b28fdeeaf4eca3c9c002170bb2700085c2000fabd3b2bb27005abae3c9c0009708000011ab9e00000110e080006ae43823c9c016aebbb2700025c2
noncomputable def c45trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfdea357953ef7a8d5e54cfde8b57953ef7a2d5e54c07ea357953000e8d5e44e4e580006239396000182c0038002913000e2d5e44c07e8b57953
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114288168650) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112700737381) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x46802d235716ae00200010000), (unpackWindows 11 3 5 0x1def4fde80fdef647ec8079764e3c9d272c0038000), c45t⟩
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tll.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlr.values = true := by
  decide +kernel
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4066394540136) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trl.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trr.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114288168650) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112700737381) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 120675427
noncomputable def c46tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14c562b8bd483158ae2f515380118bd483140462f500780118bd484e00462f51538000042084e000010814c50000420000000004000780000408831400010814c50118bd4
noncomputable def c46tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9c2f5c55d8000000022019c2e8c55d818abd7157603c2f5c55d8270b800876062ae8c55d818ab800876054e18ae2f5213862b8bd43c2e0021d80f0ba315760
noncomputable def c46tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32315771860) c46tlll c46tllr
noncomputable def c46tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe00231058a98008c4162995c570a4f065715c299c195c570a58a62315c293c188c570a4f060008c2900015c548058a60008c299c1800230a67062315c29
noncomputable def c46tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x83140439974078010e65d3c275c57106709d715c4153140439976709a315c41000f5c571058a9a315c419c260023104003a315c413c268c571058a9d715c41
noncomputable def c46tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033342323777) c46tlrl c46tlrr
noncomputable def c46tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36786689) c46tll c46tlr
noncomputable def c46trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x531404626ca0c501189b200018a90e080000118a9e00018ae2a7953862ae65d84e18ab99760c562ae65d84e004399754c562ae65d01e18ab99740000044382
noncomputable def c46trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54e00462b3a1380118ace53140462b3a0c50118ace01e00462b3807862b89b254e18ae26c94c562b89b254e004626ca13801189b283158ae26ca13862b89b2
noncomputable def c46trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32213404082) c46trll c46trlr
noncomputable def c46trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62988c554ecf06231553b629800214ecf06000853b9c1800214ec0038002813000e8c5604d53862b8ace83158ae2b3807862b8ace84e18ae2b38003d715813
noncomputable def c46trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c275c5618e709d7158633c268c5618e709a31586362a75c5618cf0980088639c26002218e706571553b62995c554ecf06571553b62a6002218d8a9a315863
noncomputable def c46trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2681706992955) c46trrl c46trrr
noncomputable def c46tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1427374836430) c46trl c46trr
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1458142504541) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x18ae008c5715462a00200010000), (unpackWindows 13 3 5 0x4e133c26c54e1382a7001e13830f06314c8314a6280038000), c46t⟩
theorem c46tlll_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlll.values = true := by
  decide +kernel
theorem c46tllr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tllr.values = true := by
  decide +kernel
theorem c46tll_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32315771860) c46tlll c46tllr (by decide +kernel) c46tlll_closed c46tllr_closed
theorem c46tlrl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlrl.values = true := by
  decide +kernel
theorem c46tlrr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlrr.values = true := by
  decide +kernel
theorem c46tlr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033342323777) c46tlrl c46tlrr (by decide +kernel) c46tlrl_closed c46tlrr_closed
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36786689) c46tll c46tlr (by decide +kernel) c46tll_closed c46tlr_closed
theorem c46trll_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trll.values = true := by
  decide +kernel
theorem c46trlr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trlr.values = true := by
  decide +kernel
theorem c46trl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32213404082) c46trll c46trlr (by decide +kernel) c46trll_closed c46trlr_closed
theorem c46trrl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trrl.values = true := by
  decide +kernel
theorem c46trrr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trrr.values = true := by
  decide +kernel
theorem c46trr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2681706992955) c46trrl c46trrr (by decide +kernel) c46trrl_closed c46trrr_closed
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1427374836430) c46trl c46trr (by decide +kernel) c46trl_closed c46trr_closed
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1458142504541) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 120715427
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30030c30c0332300340032000f800010c007300000000c000300f000c1
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 120747427
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38008e4901e42e6eb54000239720193d6000b8c40790b97abd01e40473370f2c800887000000000401eb6000010001e400010200000002201
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x93d6000188cf2a805cdee000e000a44c003a3979133c9e0172eb8f2780085c200000110e0800072e438200000472e78f2a805cdde
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32481806309) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8e005c472e00200010000), (unpackWindows 5 3 5 0xf23c9f27ac0038000), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32481806309) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 120755427
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc1cc3040cc1003043001cc00430c130cf33cc0300f3300000000c000cc3000001
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30f3cc30c30c3003cc00f30c300cf8003e300f80032300f4c33d00cc8c33e
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 120795427
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30030c30c0332300f40032000f800010c007300000000c000300f000c1
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 120643447
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c130cf0000100000c000300f03001
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30cc33e0c00c30c3000f8c03ecf304003200cc8033e
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 120651467
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x63182b4d9560c60ad3655855e000aca400022d3201655e000aca40038008b4101e0045ab320c60056acc3c18015ab30078000040800000000402af500001006318015ab300000002201
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe8b4e04e1578000523655e000142e0ca80027da3c2a0021f6800380028133c2a015a6f98ca80569be832a015a6f80005a6438201e02b4d95400000443820000045a6798ca80027da
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032414115413) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8b005645a600200010000), (unpackWindows 11 3 5 0x78560cab19501e10abd9579e0c8318c6300038000), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032414115413) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 120659467
noncomputable def c53tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x49b44000278a6185200879b640000000021004000021e64401317480000202001d200879b640000000000801b44a000002000074800002020785200879b64
noncomputable def c53tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x48c70000239e401d209e64c6d1e148279931b6185209e64c6d48c5c00087924748c00279c651e148879950c6185221e654310001c00087926148c00279c65
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2002023502897) c53tll c53tlr
noncomputable def c53trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x85230021e657878617995214a86185e6548528748c0087995e8526c009e651800077995214a00001e6441c0800000087991e1d26c009e651801e17995214a
noncomputable def c53trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x861848799494d23170000923b007848799494c786121e652530001c0002484c000721e6521385230008e5dc8749b0002117a8526c000845e926d100000a23
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128144646575986) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2164482) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x878009e21e640008000080000), (unpackWindows 14 3 6 0x86184786100786149b1d26d23178614878520074926d185230748c0001c0000), c53t⟩
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tll.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlr.values = true := by
  decide +kernel
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2002023502897) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trl.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trr.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128144646575986) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2164482) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 120667467
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21778002d29ef60016af90000000220100008d54804078011abd400000000402ef5000010001e00001020fd8005abe4
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1aa90e0bbd80b5565d00000110e080780b5565d3f602d664c7bd80b59931000e0023504fd80b5565d
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32224155953) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xec18016b35bbdeeb32ec23c18016b35807eeb32ec23c2e016aafbb0b805aabe000faccbb08fdeeb32ec2
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef7a2d6612c07e8b5984b3f7a2d6612c003a3558133c2e0021faa177800050b000e000a04e1778000523
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4057536145386) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1157790) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x46802d0b5946aa00200010000), (unpackWindows 11 3 5 0x1def4fde80fdec2e785fbd81fb001e10bbc0038000), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32224155953) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4057536145386) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1157790) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 120691467
noncomputable def c55tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d44a5206d43835729481b50e1d44a2206d43875128281b50e0d5ca0a06d43835728881b50e001d239e6080829d4606ce78a0000039e602000000000000801d44a000002000074800002021275181b39e28
noncomputable def c55tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d44a79481d6c00749e52075b1d44a6d481d6c75129822075b001d260881d6c00749b52075b001d200881d6c75128e22075b001d200281d6c75129b39e5181d44a00281d6c75128022075b001d238881d6c
noncomputable def c55tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 32240803400) c55tlll c55tllr
noncomputable def c55tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1275181b5202928d5e06d480a527516ce2202949d44000280a4a7516ce2202929d4606d480a400002206c40100001b39e607400000000840100748e79835d1d44a81b3887800001e6021004a7510000a029
noncomputable def c55tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x75128881b39d401d22206ce750001de6088125d44a0a06ce7500748281b39d5129d6ce798451d275b39e6115d44a5206ce3529d44e79480a5275139e5202900749481b38d4000700022049
noncomputable def c55tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320333721968681) c55tlrl c55tlrr
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 514890240757108) c55tll c55tlr
noncomputable def c55trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x749d6d481b4644a75e5206d18749d38881b461d27400a06d19129d38881b4644a75b5206d18000000881b1e0000182206c7800006021070200749481b39d40000002107020000206c41c09129d00281b46
noncomputable def c55trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x44a75e6084608749d798211821d27400084609129d6ce211821d275b3884609129d000091821d27400024609128d6ce7976244a35b5206d78748d6d481b5e1d235b39e5d89129d00021182
noncomputable def c55trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128219693456198) c55trll c55trlr
noncomputable def c55trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1275100000a2329d4606ce288c00075206d2130001c281b484c00072206d21329d440000288d275100000a0b0001c0002484c749d39e511821d27606d44609129d39e5118229d440000282c000779809213
noncomputable def c55trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x28d5e06ce29ed235781b38a7b49d45481b294ca7516ce78a5349d45b39e294ca7512206ca5349d44881b294ca7510a06ca5329d44e798288d275139e60a2349d44281b294ca7515206ca53
noncomputable def c55trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 324705998572067) c55trrl c55trrr
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301942672003458) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 514890645556853) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x79481b52060880e2200088000a06ce79481b2206c281b39e60e79481b5206ce79821b38800021e602000080000), (unpackWindows 12 3 6 0x1d275129d48d5ca35700749275129d44748d44a35d44a0001c0000), c55t⟩
theorem c55tlll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlll.values = true := by
  decide +kernel
theorem c55tllr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tllr.values = true := by
  decide +kernel
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 32240803400) c55tlll c55tllr (by decide +kernel) c55tlll_closed c55tllr_closed
theorem c55tlrl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlrl.values = true := by
  decide +kernel
theorem c55tlrr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlrr.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320333721968681) c55tlrl c55tlrr (by decide +kernel) c55tlrl_closed c55tlrr_closed
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 514890240757108) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trll.values = true := by
  decide +kernel
theorem c55trlr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trlr.values = true := by
  decide +kernel
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128219693456198) c55trll c55trlr (by decide +kernel) c55trll_closed c55trlr_closed
theorem c55trrl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trrl.values = true := by
  decide +kernel
theorem c55trrr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trrr.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 324705998572067) c55trrl c55trrr (by decide +kernel) c55trrl_closed c55trrr_closed
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301942672003458) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 514890645556853) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part032
