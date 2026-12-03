import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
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
