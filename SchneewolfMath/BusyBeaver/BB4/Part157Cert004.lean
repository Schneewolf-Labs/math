import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part157
noncomputable def c522M : Machine 4 := unpackMachine4 21735868817
noncomputable def c522tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f031003c730313cfc3f3f03c0c7c3f00cfc303f0000c003f030fc333f0
noncomputable def c522tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cdfffc4300dcc0343ff1cffc4cff103fc70ff1f3fc4fff1
noncomputable def c522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c522tll c522tlr
noncomputable def c522trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff34c0020ff373fcd3ff370fcd33f37f3cdccf34f3cd03f37cfcd
noncomputable def c522trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0ffcc0cc00ffc03fcc3fef0ff803fe303fbc0fec0ff83033
noncomputable def c522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c522trl c522trr
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c522t⟩
theorem c522tll_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tll.values = true := by
  decide +kernel
theorem c522tlr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tlr.values = true := by
  decide +kernel
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c522tll c522tlr (by decide +kernel) c522tll_closed c522tlr_closed
theorem c522trl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522trl.values = true := by
  decide +kernel
theorem c522trr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522trr.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c522trl c522trr (by decide +kernel) c522trl_closed c522trr_closed
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 2) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 21748668817
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0fc4c0d3334ff000c0cf00fc00f1
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3fe30cf0fec00b03e03f83fe
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 21755068817
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002cc08f0d3334fcd03c43f100c00f00fc0c0d
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03ff3fe30ccf33c0fb33e330b3c23f0b0fe
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 21758268817
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff303fcc33c3fb3fe33cf0023334fcd0fc40300fc00f1303703e
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 22980668817
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f10c03433f1ccfc4f3f1303c7c0f1000c30030003c403f1
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fc3033cc0cc00ff30008c00e0c334f0cdfc337c00e
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 23012668817
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0334300d00334f3f10cfc733f1fcfc4c3f100fc703f1003c400300c0c33030c03c7c3f1
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03ff00ff303ff3033f00f83033003ff003e30008003e3c337c0cd0c33730cdfc334c03e
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 24257468817
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03cc3f30ccf3c230ccf33c30b002cc08c0d00c00f13c343c2
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 8270588817
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5500003822aa40001838055000391d000a0001434002c20e50d0155485e5b4aade290bc00000000ca04000420e18000000000600aa380001802ab68a42f0000041c3281
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55011484b01554c5212d5260114c432aa48a628ccaa96298a3354994c5310c002a29082b000b8a420ad52600004032aa48a41978aa9629065e00014841c5caa90008a33
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22903066042) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x314c2298a62804531482290a42108380040000), (unpackWindows 4 3 5 0x2aa402a80028000), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22903066042) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 21070588817
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x555a90c3e015548430f80552290c3e01540000e08002d20f50d0154000e474aa9000060e000a000143400000032810001078ca04000420f18000000000600aa380001800001483c600002c20f50d
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x555a96a630155485a98c0552296a632ab14b52d0caac0114b432ab10b52d0c055011484b2ab08a42d0c002d2d482b2aa400228cc002a29082b00014841e5c0005a90797000b0b520acaac5a90b43
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453309559811) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a96452d485a96a42d402296a411485210a41f083c0040000), (unpackWindows 4 3 5 0x2aa402a80028000), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453309559811) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 1038588817
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c0c3003c00f1
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c0c800ec038ccd30340cdc337ccd
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 3790588817
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032cf34032c334c0d03343cdc3c7c3103c403100c0c3030c400d
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf033fff3003c3cfcfcf0f30fcc03303383ce03ccff3
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 5070588817
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe033b0cd00cb032c3c4c0d00c0c3003c40cd
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c00f033c3cf0fcf3f300cc0f3c3ccff3
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 16590588817
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xeff37032f3370cd3334fcd30340f1c3c4c3100c0c30f0c40cd
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfff03ffff300fc3ffcfcf0f30fcc033c33b3ce03ccff3
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 17870588817
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0e30c8ccdc0c800e03370f13037c3000c0c3003c70cd
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff03fcfccff3c3ff0f333cf0333f3803303cc3f3
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 22990588817
noncomputable def c536tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c536tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8fcdff343cdc334ccdf3373cd
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c536tll c536tlr
noncomputable def c536trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc0f3c3cc3cec0380cec33b3ce
noncomputable def c536trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffc0ff3fcfff300fc3ff
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tll.values = true := by
  decide +kernel
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tlr.values = true := by
  decide +kernel
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trl.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trr.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 414588817
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc003300c8000ec0038300d003373030000c03030003c4c0cd
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 542588817
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c30f0c30f1
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c00e00cb03230cb00e
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 8286588817
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f000e3000c30030c034c0cd000c33030003c4c032
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 21086588817
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c003f30038c032c0038c0033033403f10c03400f0000c33030003c430cd
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 1054588977
noncomputable def c541tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3300cf00f3c33cf0cccc030f0000c33030cf0c330f0
noncomputable def c541tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd333343ccd00f34c0cd00fc4300d0f03430cd
noncomputable def c541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c541tll c541tlr
noncomputable def c541trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30ec3038cc0ec0c3b000e330c8033230cc8c00e
noncomputable def c541trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc333330cc3c3300cccc033c03380ccec33383033
noncomputable def c541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c541trl c541trr
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c541t⟩
theorem c541tll_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tll.values = true := by
  decide +kernel
theorem c541tlr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tlr.values = true := by
  decide +kernel
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c541tll c541tlr (by decide +kernel) c541tll_closed c541tlr_closed
theorem c541trl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trl.values = true := by
  decide +kernel
theorem c541trr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trr.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c541trl c541trr (by decide +kernel) c541trl_closed c541trr_closed
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 1054588997
noncomputable def c542tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0cc3c00cf00f3c33330000c33030cf0c030f0
noncomputable def c542tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd0c334cccd0f3343c0d003c403f10c034c0cd
noncomputable def c542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c542tll c542tlr
noncomputable def c542trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30ec3038cc0ec0c3b000e300c8cc3230cc8c00e
noncomputable def c542trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc333330cc3c3300cccc033c03380ccec33383033
noncomputable def c542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c542trl c542trr
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c542t⟩
theorem c542tll_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tll.values = true := by
  decide +kernel
theorem c542tlr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tlr.values = true := by
  decide +kernel
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c542tll c542tlr (by decide +kernel) c542tll_closed c542tlr_closed
theorem c542trl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542trl.values = true := by
  decide +kernel
theorem c542trr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542trr.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c542trl c542trr (by decide +kernel) c542trl_closed c542trr_closed
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 1054589177
noncomputable def c543tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0c3f33cf0033c03cf0ccfc33f300c3c33c30000c33030cccc330f0
noncomputable def c543tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f34c0320f33403cd30f34c0cd0c334300d003c403f10f034cccd
noncomputable def c543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c543tll c543tlr
noncomputable def c543trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c3800cec0c38c30ec3c38c00ec303803f230cc8cf32c0038cc0e
noncomputable def c543trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf330f0cc033330cccc0330c0cc03ce0333b0ccec0f38cc33
noncomputable def c543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c543trl c543trr
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c543t⟩
theorem c543tll_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tll.values = true := by
  decide +kernel
theorem c543tlr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlr.values = true := by
  decide +kernel
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c543tll c543tlr (by decide +kernel) c543tll_closed c543tlr_closed
theorem c543trl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trl.values = true := by
  decide +kernel
theorem c543trr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trr.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c543trl c543trr (by decide +kernel) c543trl_closed c543trr_closed
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 1054589197
noncomputable def c544tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfccffc000fcccfc03cf0cf3c00ff0cc3c33f300c3c33c30000c33030cccc00cf0
noncomputable def c544tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff34c0320cf3403cd30f34cfcd33334c0cd0c334300d00fc40ff10f0343ccd
noncomputable def c544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c544tll c544tlr
noncomputable def c544trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cce303380cce0033b0f0e33c3b00cec0c3b0c0e3303b000e30cc8cf3230038c30e
noncomputable def c544trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc03f30cccc033330ccccf33330ccc0330c0cf0fcec0f38c3ce33f383c33
noncomputable def c544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c544trl c544trr
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c544t⟩
theorem c544tll_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tll.values = true := by
  decide +kernel
theorem c544tlr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tlr.values = true := by
  decide +kernel
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c544tll c544tlr (by decide +kernel) c544tll_closed c544tlr_closed
theorem c544trl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trl.values = true := by
  decide +kernel
theorem c544trr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trr.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c544trl c544trr (by decide +kernel) c544trl_closed c544trr_closed
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 1182588837
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30370f133c7cf13033c0c00c303030c00f1
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf2003803303cb0f203370cdc0c8cf2
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 1182588857
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037c3103c70f1f03303100c0c303030c31
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3c800e00cf0f2c33703203c8cf2
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 1182588877
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f13037c0c00c0c3030300f1
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cccf2c0c80f2c3cbcf2
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 1182588897
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f13037c0c00c0c3030300f1
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cccf2c0c80f2c3cbcf2
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 1182588937
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0038c03330334c0320c3c8f00c003c4000c000c330300c030300d
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 1182588957
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c400dc037c0c00c0c3030300f1
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333c800e00cc0f2c334032c0cb0f2
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 1182589057
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f13037c3c00c0c3030f3c31
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cccf2c0c80f2c3cbcf2
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 1182589137
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc034c0cd003c40cfc00ff00ff10fcf0f03c0ccf003f0000c3303003fc030fc
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc3f33300ccc3ce33f3803330333b000e3033830f20ff34c032033c8ccce
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 1182589157
noncomputable def c553tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3c3c3cf0cf000c0c303cc0c3c
noncomputable def c553tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34ccd0f340cdc3c4c0d3c370cd
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c553tll c553tlr
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333cccf033c33803330cf30ec03830e33cb33203cb0f200380ce
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c553t⟩
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tll.values = true := by
  decide +kernel
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tlr.values = true := by
  decide +kernel
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 3806588817
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c03f303fcc00f3000ccc0330c3cc000e30334c0320c0340030cc0c000f100337000e
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 16606588817
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc03ff0c0ccc00e300cc30f3300c8c0cd0c33400f1000c330300c037000e
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 21726588817
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcd300c8300d3033433cd03fc000f1000c3303000fc00ff1
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3f330c3cc0cff33f38c03330338ccce30f383333
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 23006588817
noncomputable def c557tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03400f100fc40ff1cccc330f0000c33030cf0c33cf0
noncomputable def c557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3320cf34c032330c83ccd3033430cd33334c3cd
noncomputable def c557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c557tll c557tlr
noncomputable def c557trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ccc0cec3338cccec0c38c30e3003b0c0e3303b00ce
noncomputable def c557trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0f3cc00ff033fc3333330cc3c3330ccc30f3
noncomputable def c557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c557trl c557trr
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c557t⟩
theorem c557tll_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tll.values = true := by
  decide +kernel
theorem c557tlr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tlr.values = true := by
  decide +kernel
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c557tll c557tlr (by decide +kernel) c557tll_closed c557tlr_closed
theorem c557trl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trl.values = true := by
  decide +kernel
theorem c557trr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trr.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c557trl c557trr (by decide +kernel) c557trl_closed c557trr_closed
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 430588997
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aadcc730d0aad80087e000208c730d0aab231cc340021cc730d0002f3149a82aac00230d0000731418000000000600aa38000180000a8c526a0aab001cc34
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55010fb6d01540e3edb4002f31450d00018a4e0540550003b1d00018a0ca04002800050d2ab68c71f80aadf31c7e00000000ca04002a31450d
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733768435680) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1558e6374956680004030021cc51b380550118dd201540e63748aab231c6be2aadcc71af8aab00086be01540000e08aab000068e2aac0071af800823146ce
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15668398e73559b8e639cc0556398a5b559a00039cd5668118e73041b8e6394c0550118a5b00018e6290c1068118e53041a0e6394c0550398a5b
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470623649315) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22921411437) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x398e231c00398e601cc0118e6288c500040000), (unpackWindows 5 3 5 0x1556002002a80028000), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733768435680) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470623649315) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22921411437) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 8302588817
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0df0c00f100c303030c30f1
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0f8c03003f032c334ccdf33403e
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 1070588937
noncomputable def c560tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x240f478d0aad0009e34002518c78d00097a31e34016e0f62aa0002c7d8aa800000000600aa38000180ba9e0003c90002fbd8aa8
noncomputable def c560tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5547dec3c015518fb0f00557a3ec3c01540f7b0f00597bd1e3400251f478d005947d1e340025ef478d0b75001ec3c
noncomputable def c560tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23894761012) c560tlll c560tllr
noncomputable def c560tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa783def442a9e007bd10aa7c63ef442a9fe8fbd10aa7c7d1f442a9f18c7d10aa7fa31f442a9e0f47d10aa7fbd1f44
noncomputable def c560tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b159150000000ca040004795281000a0001434002fa3cac82a9fef7bd10000463cac80001e8f2b20055013cae8
noncomputable def c560tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732233068356) c560tlrl c560tlrr
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22946901052) c560tll c560tlr
noncomputable def c560trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1640f61b5805500003822ab40001a3800903d86d6000b18f1554002fa3c5550154000f474002a795ba9016e04f1554002fb1595d
noncomputable def c560trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5503d17f22dd40025fc805546317f20155e8c5fc8009463c6d601651f61b580097bd86d60165ef61b580097a3c6d6
noncomputable def c560trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2491254486) c560trll c560trlr
noncomputable def c560trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12683de8e32c9b18fa38c126fa3e8e32c9be8fa38cb26801e8e30155ef45fc95a68000483049a007a38c126c63e8e3
noncomputable def c560trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x126fbd18f3049be8c63cc12683d18f3049b1f463ccb26fbde8e3049b1f7a38cb26c7de8e3049bef7a38c126c6318f3
noncomputable def c560trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766253066467) c560trrl c560trrr
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22892320754) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75061525) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1ef7a3ef03def47d18f800f7a3c8c7804f3dec47d807b1ef463e883d1f46318c40048000), (unpackWindows 8 3 5 0x2ab402dc05900122dd402a80028000), c560t⟩
theorem c560tlll_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tlll.values = true := by
  decide +kernel
theorem c560tllr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tllr.values = true := by
  decide +kernel
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23894761012) c560tlll c560tllr (by decide +kernel) c560tlll_closed c560tllr_closed
theorem c560tlrl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tlrl.values = true := by
  decide +kernel
theorem c560tlrr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tlrr.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732233068356) c560tlrl c560tlrr (by decide +kernel) c560tlrl_closed c560tlrr_closed
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22946901052) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trll_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trll.values = true := by
  decide +kernel
theorem c560trlr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trlr.values = true := by
  decide +kernel
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2491254486) c560trll c560trlr (by decide +kernel) c560trll_closed c560trlr_closed
theorem c560trrl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trrl.values = true := by
  decide +kernel
theorem c560trrr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trrr.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766253066467) c560trrl c560trrr (by decide +kernel) c560trrl_closed c560trrr_closed
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22892320754) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75061525) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 1070588957
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc70cc00c0c300330331
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c33703200fbc0d33c7cf130340cd
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 1070589157
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70fc00c0c3003f00f1
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0c803ec0f8ccd30340cdc337ccd
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 10222588817
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcc40f1c3c733100c0c300cc4f31
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00f8c33033f0cd3037c0d0337032
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 23022588817
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0f8c3303ff032c334ccdf33403e
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 52988817
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc70f1ffc00f10fc73f0f3c03f0c3c003030c00f033c0ff0
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fec3f83fec0fb03200f80fe3f343cdcf34ccd03370cdf337fcd
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 7739388997
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003f003e0003cc0f2300c800f2000f800cd003c4300d0c03000300c0c33030cc030c0cd
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 7739389197
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300d0cc37333c003c40cf10ccc3303c000c3303000cc0333c
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c033e3033c0ccf033c8ccf203334c032303cb003e
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 20798588817
noncomputable def c568tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff003c43f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c568tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf370cd3337ccdffc4c0d0fc73f13fc40cd
noncomputable def c568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c568tll c568tlr
noncomputable def c568trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330c3fecff80c3c0f80feff3703200fb0fe
noncomputable def c568trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffff0c03f0f0f3c33f0f03f
noncomputable def c568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c568trl c568trr
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tll_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tll.values = true := by
  decide +kernel
theorem c568tlr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tlr.values = true := by
  decide +kernel
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c568tll c568tlr (by decide +kernel) c568tll_closed c568tlr_closed
theorem c568trl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trl.values = true := by
  decide +kernel
theorem c568trr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trr.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c568trl c568trr (by decide +kernel) c568trl_closed c568trr_closed
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 446588897
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x334c0cd0c03400f1033c4330dcc0303330cccc33030000c0303000cc3330c
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc33330c00c3c0cf8c0033030c003ec00f8c0f233334c032333c8033e
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 446588977
noncomputable def c570tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ccc0333c0cccfc330f0cf3c33ff00fcc03330cccc33c30000c3303000cc33f30
noncomputable def c570tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cd03334cccd0fc343c0d0cc34c0cd033c73fcc003c73ccccfc3330ccccf30300d
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c570tll c570tlr
noncomputable def c570trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3033e330f8033e300f8cff2c00fb0c3e333c8cf32303c8cc32300c80c3230cc8c3f2
noncomputable def c570trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f0ccfc33330c30c30330c3cc3c3ffb0cfec0ff8cf3e03cfb0f3ec03f8c0c3
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c570t⟩
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tll.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlr.values = true := by
  decide +kernel
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trl.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trr.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 446589077
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ccccc3303cfc0f00330000c33030fc0c03330
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd0cc34c0cd3c3340cf13ccf3f33c003c4300d
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf23c3cbf0f2333cbf03233334c0323c0c8c0f2
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc33c30ff0c30330f033ec00fbc03e00cf8c0c3
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 446589097
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc34c0cd033c7333c003c4300dcc0f333300c0f00330000c330300ccc0333c
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccc33f30cf0c33c00cc0c30330f003e00cf8c0f233334c032333cb033e
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 446589177
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0333ccccf00f3c0ccc00f30000c3303000cc3303c
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d033c4300d0cc373ffccc3f33cfcccff000f1
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212796) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf8cff2c00f8033e033c8ccf203334c032303c8c3f2
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30330c03c30cf0ccffe033f8ccfe30ff8c0c3
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212796) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 510588817
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcc40f1c3c733100c0c300cc4f31
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c03e030f0cd3037c0d0337032
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 574588817
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0320cf340fcd3033400f10c03403cd0cfc03cf03f3c030f0000c330303c3c03ff0
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc300f0c33c33030c03fe03ff80cc3033f800fe303fb003e0ccc80f3203cf8ccfe
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 3198588817
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cdf0334300d0c3c730f13c034c331003c40331000c33030c0cc700f1
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fcf03ccc0f0303f0c0ff303cf3033030c3303f00cb003eccc0fc0c3
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 4478588817
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff0cffc033f00f3c33cf0ccfc33f300c3c33c30000c33030cccc330f0
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc8c33233f34c032330c803cd30f34c0cd0c0343c0d333340fcd
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff80ffe033fb0cfe00ffb0f3e003fb0c3e33ccb003ec0cfb00fe
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f0c0c0f00f0cc3c303f0c3f033030c33030000c0c0303c0cccc3
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200702) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200702) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 8318588817
noncomputable def c578tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c8c3cd33f34c0cd003c4300d0f034cccd
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c578tll c578tlr
noncomputable def c578trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33fb0f3ec03fb0c3e30cc8cf32c00fb033e
noncomputable def c578trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc3c333f0cc0c3c3ff833030fc0cccc3
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197630) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c578t⟩
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tll.values = true := by
  decide +kernel
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlr.values = true := by
  decide +kernel
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trl.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trr.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197630) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 9598588817
noncomputable def c579tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x14a00348740014405010050002834003290e15ab535cc600ede9e23c80000000c00a1c0003005870000c0000000c501
noncomputable def c579tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2f580007026ea7319b5403b88e6dd14a0001c09b7c036f717ef00058d4015c51b4115b35c7d4456e0b2a7d
noncomputable def c579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 203339911709) c579tll c579tlr
noncomputable def c579trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1c51017000208200c001820803000e18200dba9c835b25920003438e9a9e298e00ee32de4aa98d729c6
noncomputable def c579trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1b7dc82cbf6ea729e26c03b8a789b15ba78caadfbcd7205b000a7860ec528035c4bbd600d712c0178ca46f
noncomputable def c579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 349639723) c579trl c579trr
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 44157635854) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0xa78e32e2972972035ce1871400d608208000), (unpackWindows 9 2 6 0x7ef6ea6df15bbd600e14a005000), c579t⟩
theorem c579tll_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tll.values = true := by
  decide +kernel
theorem c579tlr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tlr.values = true := by
  decide +kernel
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 203339911709) c579tll c579tlr (by decide +kernel) c579tll_closed c579tlr_closed
theorem c579trl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579trl.values = true := by
  decide +kernel
theorem c579trr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579trr.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 349639723) c579trl c579trr (by decide +kernel) c579trl_closed c579trr_closed
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 44157635854) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 15998588817
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30337c0cdfc3c4300dfc037f331003c43331000c330303ccc4f0f1
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3fff0ffc0c3030fc3c3f3cc0ff303f00cb003e0cc0cc0c3
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 21118588817
noncomputable def c581tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0cffc330f0033c33cf0cccc33f30000c33030cf0c000f0
noncomputable def c581tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032330c83ccd30f34cfcd3033430cd00fc4300d0f034cccd
noncomputable def c581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c581tll c581tlr
noncomputable def c581trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fec33f8c33ec3cf8cf3ec30f8cc3e33ccb003e300fb033e
noncomputable def c581trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f00cfc3cc330f0ccfc33030c30c3c3ff833030fc0cccc3
noncomputable def c581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197630) c581trl c581trr
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c581t⟩
theorem c581tll_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tll.values = true := by
  decide +kernel
theorem c581tlr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tlr.values = true := by
  decide +kernel
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c581tll c581tlr (by decide +kernel) c581tll_closed c581tlr_closed
theorem c581trl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trl.values = true := by
  decide +kernel
theorem c581trr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trr.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197630) c581trl c581trr (by decide +kernel) c581trl_closed c581trr_closed
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 22398588817
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c8c3cd33f34c0cd003c4300d0f034cccd
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33fb0f3ec03fb0c3e30cc8cf32c00fb033e
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc3c333f0cc0c3c3ff833030fc0cccc3
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197630) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197630) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 9854588817
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1ccc4f3100c0c300cc7f31
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c0f3c3cc0cfc0c803ef0340cdc334c3e
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 22654588817
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc334ff1ffc4c0dc3c43f100c0c3003c73f1
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03f803ec0f8c3e3f37fcdf3343cdcf37032
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0f3c3cccf3cff8ffe33fbcfe0ffbffe
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3fcfff303ffcff
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 1086588977
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf340fcd03fc4300d303343ff003f3033f0000c3303003fc000f1
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff333ff8c0f30cfcc03fe30ffb003e300c80f32303f80ffe
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 1086588997
noncomputable def c586tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c403cc03f3033f0000c33030033c00ff0
noncomputable def c586tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3433cd03f3430cd03fc4300d303343ccd
noncomputable def c586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c586tll c586tlr
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcc30f303cccc0f30f3cc0ffe00ff8c3fe303fb003e300f8cf3e333f8cffe
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c586t⟩
theorem c586tll_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tll.values = true := by
  decide +kernel
theorem c586tlr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tlr.values = true := by
  decide +kernel
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c586tll c586tlr (by decide +kernel) c586tll_closed c586tlr_closed
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part157
