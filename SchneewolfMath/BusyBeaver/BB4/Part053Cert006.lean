import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c534M : Machine 4 := unpackMachine4 15104677247
noncomputable def c534tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc030303c0cf00fc0c300cc00000c000303cc0
noncomputable def c534tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc37f31003700d0cc73313f30031c0c4f31
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c534tll c534tlr
noncomputable def c534trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc23f0bfc2cf34c023c37f0dc334cc2
noncomputable def c534trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffcfcc03f03cf0f30fcf03f
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tll.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tlr.values = true := by
  decide +kernel
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trl.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trr.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 15104677267
noncomputable def c535tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c0cc30003c030f03c0c00000330003030030c0
noncomputable def c535tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3103cc43f31cfcc4f331000c43331cccc7f331
noncomputable def c535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c535tll c535tlr
noncomputable def c535trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c23000830023c308c30d30037c00d00c37c30d
noncomputable def c535trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ffc03cfc03f303fcc0333cf0bf3c2c00cc00f3
noncomputable def c535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c535trl c535trr
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c535t⟩
theorem c535tll_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tll.values = true := by
  decide +kernel
theorem c535tlr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tlr.values = true := by
  decide +kernel
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c535tll c535tlr (by decide +kernel) c535tll_closed c535tlr_closed
theorem c535trl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535trl.values = true := by
  decide +kernel
theorem c535trr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535trr.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c535trl c535trr (by decide +kernel) c535trl_closed c535trr_closed
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 15104677447
noncomputable def c536tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc030f03c0cf00fc0c300cc00000c000303cc0
noncomputable def c536tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034f31fcc400df0c43313ff0031c0c7331
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c536tll c536tlr
noncomputable def c536trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf308c02f008cc2fc37ccd0c3730d3c37fcd
noncomputable def c536trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f3c0ff0ff03cf0f3ff08033c0cc3f3
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tll.values = true := by
  decide +kernel
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tlr.values = true := by
  decide +kernel
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trl.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trr.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 16384677207
noncomputable def c537tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4fc0ff003c00000cc0f3033c0
noncomputable def c537tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc34c0d0c34f3130c4331ccc7f31
noncomputable def c537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c537tll c537tlr
noncomputable def c537trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08cc2f308c02fc34ccd3f37c02
noncomputable def c537trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc3f3c0cc0f3c3cf3f3
noncomputable def c537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c537trl c537trr
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c537t⟩
theorem c537tll_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tll.values = true := by
  decide +kernel
theorem c537tlr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tlr.values = true := by
  decide +kernel
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c537tll c537tlr (by decide +kernel) c537tll_closed c537tlr_closed
theorem c537trl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537trl.values = true := by
  decide +kernel
theorem c537trr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537trr.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c537trl c537trr (by decide +kernel) c537trl_closed c537trr_closed
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 17699877207
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcc4300dcfcc40f310fcc4ff31f0f0003c030f0030c000000f000cc3000031
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03fc00f3cc0f8c033c03cc33c23cf0bc30d00c34c30d0c00bf3c2
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 18944677547
noncomputable def c539tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc7c3c00c3f330fc00f0303c00000030c0cc300c3c0
noncomputable def c539tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c34ff31ffcc4030df3cc43f3103cc70f3133cc73f31
noncomputable def c539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c539tll c539tlr
noncomputable def c539trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0833c2ccf08f3c230f37c3cdf0c3403cdc0f343002
noncomputable def c539trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff003ff00ff303fc303f3c0cc00f3c03cf303f
noncomputable def c539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c539trl c539trr
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c539t⟩
theorem c539tll_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tll.values = true := by
  decide +kernel
theorem c539tlr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlr.values = true := by
  decide +kernel
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c539tll c539tlr (by decide +kernel) c539tll_closed c539tlr_closed
theorem c539trl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trl.values = true := by
  decide +kernel
theorem c539trr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trr.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c539trl c539trr (by decide +kernel) c539trl_closed c539trr_closed
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 25344677367
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3020cc430d30083cc0000cc00f00031
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fcf03fc3fccf33f0b03303cc3f3
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 25344677567
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0830d3008cc20ff00310000cc00f00331
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fccff3c0cc0f333cf03f
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 1024693207
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfccf02c0cf33300c430d0000cc03f00c02
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 1024701207
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfccf02c0cf33300c430d0000cc03f00c02
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 2304709207
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc4030d300c73cc0000c40331c330330c00330300c00000300000c3003cc0
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003cc30f00ccf3cc2300ccc333cc30b3c020c3080c020c00b30020f0083cc2
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 3613509207
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd42e0000c080565274ee9675949d3ba59a8013475d2b340025747acd00095d166a00002f840005274281eb349a4e9e00000002281000a00268c00000000100d42e00268600002693a182b349a4e9e00000134715
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19d60134d4f66bc04d26ec0560134d4feb3400620bc05600004832b3400620bc00301349bbeb3a9a4d948002a6936522b3a9a4d948acd268ef42000a00018299a58000c26eb349a3bd0a1730000483
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40428290) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2689a4c0048000), (unpackWindows 10 3 5 0x3ace959deb34566b50bb350675802b00028000), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40428290) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 3619909207
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x958e1500000000214040000595585011593095955a01964c092556800053095955a01964c256556800053024955a00c78b0002563031e44000249a00000256556180000000000801e2dd0000020000014000958c0564c09255680
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xc78b00009a7514c7800092d65931e00024b5964c780092691596595955993114c7800926915931e00008b4900565655664c596594955993100015655664c401594955993164c78025638b400054955993115965255664c4565959559931
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91388323925549) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1964c2563a07a00530958e81e8564c2563a07a1596495953168000525654c5a0056495953169965925654c5a1596424953169931e0026912e0056424953168c78b00001d260001400003028c78b00000c0a14c78009a44b9965909254c5a
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14c80009255ad93200024956b159300256795d964c00249e57005300256795d964c00959e5764c80025654ec00060095953b14c80025654ec014c0000090315930249a81e9964c0926a07a78b300000240c564c00249e57
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1426082668666) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 627279362) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x256256542495002480009000080000), (unpackWindows 11 3 6 0x1931e14c79965915964015965930564c00530c78b000140000), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91388323925549) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1426082668666) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 627279362) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 3645509207
noncomputable def c547tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x55cc2544d4805cc7000135201f31c0004d48000530951352000005000254300000000000800c705000254180000095135060531c0004d480
noncomputable def c547tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5cc7002543854000000950e1514c70025438540000000085017d73095135200c7cc2544d4807cc7000001404000051350501
noncomputable def c547tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 410994635756672) c547tlll c547tllr
noncomputable def c547tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5cc7d44d45cc4c7d75135173114c7d44d45cc575d7513517310001544d45cc40157513517311575d44d45cc5f5d751351731
noncomputable def c547tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x31f3004d47dc575cc01351f717d73004d47dc4014c01351f7114c7000092d45731c00024b5131c40000061b455cc01351f71
noncomputable def c547tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 548790808680241) c547tlrl c547tlrr
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 548776571112981) c547tll c547tlr
noncomputable def c547trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5cc7c00133149f31c0006204214c7c00133148531c0006204200000950e1808000500000c0a31c2c00006c99731c00062042
noncomputable def c547trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x15730950e81c8c7d72544cc5200530950e81c975d72544cc52000149513314801572544cc521575c95133149f5d72544cc52
noncomputable def c547trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 548789446560850) c547trll c547trlr
noncomputable def c547trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1802544ced731c0006d02f7cc70001b40bc014c000009037d730950e81c8c7cc2543a072705180000240c531c0006d02f
noncomputable def c547trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x31c8000004d8d75cc00951c4f7d7300254713c014c00951c4f5cc8002544cedf3200095133b31f300000713c55cc00951c4f
noncomputable def c547trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91396913828667) c547trrl c547trrr
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 410994635677810) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 218824288765442) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x2542544c0013000240000), (unpackWindows 19 3 6 0x1f31f5cc7c531f7cc71731c14c70c7d77d75d75d71575c015731f31f5cc5d73055cc00530c705000140000), c547t⟩
theorem c547tlll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlll.values = true := by
  decide +kernel
theorem c547tllr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tllr.values = true := by
  decide +kernel
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 410994635756672) c547tlll c547tllr (by decide +kernel) c547tlll_closed c547tllr_closed
theorem c547tlrl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlrl.values = true := by
  decide +kernel
theorem c547tlrr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlrr.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 548790808680241) c547tlrl c547tlrr (by decide +kernel) c547tlrl_closed c547tlrr_closed
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 548776571112981) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trll.values = true := by
  decide +kernel
theorem c547trlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trlr.values = true := by
  decide +kernel
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 548789446560850) c547trll c547trlr (by decide +kernel) c547trll_closed c547trlr_closed
theorem c547trrl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trrl.values = true := by
  decide +kernel
theorem c547trrr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trrr.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91396913828667) c547trrl c547trrr (by decide +kernel) c547trrl_closed c547trrr_closed
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 410994635677810) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 218824288765442) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 4864709207
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15550130ac992a40000c080550130ac9000107c0a040000130615549404c2b24000260f818000a00260a24a9000981800000000400aa90009818aaa400260600000002281
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x301307b3015404c24fd5250000927548c000120c05500004835554000249e4aa8009542aaaa0025508aa9000954200009830c08002800050a2aaa0025508002a60f542
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931583615746) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x260983c0048000), (unpackWindows 11 3 5 0x155564aa9555aaa52548aa92aaa549402a80028000), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931583615746) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 6144709207
noncomputable def c549tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a055b50009c58aaac0027160055012dc582d540027162b550009c58000000004000002651918000a00264a37550009c58
noncomputable def c549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad5404e3766aad8138aa9000a96e2aa4b550138dd9ad6a04e2aa775a8138aa9000004c9c5405a8138aa92d6a04e2aa55ba8138aa9
noncomputable def c549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77800065) c549tll c549tlr
noncomputable def c549trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x154000120d5ba8009562aab6002558805a812d5622d6a002558ab5a800956200009938c08002800050a000a994552b75a8009562
noncomputable def c549trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aac0025b2cb550009b37000c04ca2ec0550132b47dd540002c9d5b50000b27daac000120d56b0000483ad540002c9eaab0000b27
noncomputable def c549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932120487043) c549trl c549trr
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3802389515737) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1324ca204b40048000), (unpackWindows 14 3 5 0x2aadd55656ebbad6b5a96b5016aadab75556aa2d5402a80028000), c549t⟩
theorem c549tll_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tll.values = true := by
  decide +kernel
theorem c549tlr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tlr.values = true := by
  decide +kernel
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77800065) c549tll c549tlr (by decide +kernel) c549tll_closed c549tlr_closed
theorem c549trl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549trl.values = true := by
  decide +kernel
theorem c549trr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549trr.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932120487043) c549trl c549trr (by decide +kernel) c549trl_closed c549trr_closed
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3802389515737) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 8704709207
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x8c020cc400d0c34cc03f00f000000c000300031
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3c333cccc0333308fc2c0cf0f3
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 10003909207
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c4f3c03ff000031033003cc00000030c03c300fcc0
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc080c020f008fc020fc34300200cc4030d0cc34f002
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c551tll c551tlr
noncomputable def c551trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ccfcc3300cccc333300cfc0330c3083cc203038cc33
noncomputable def c551trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3cc00f3303cc30ff33cfc3f333ccfcf33f03cfcff3
noncomputable def c551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c551trl c551trr
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551trl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551trl.values = true := by
  decide +kernel
theorem c551trr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551trr.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c551trl c551trr (by decide +kernel) c551trl_closed c551trr_closed
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 10013509207
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc403130c7c31f300fc000000c03303fc0
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bf0d0008c02f03430dfcc400d3034f0d
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0ef0380333f0bfc2fc08cc2f30800e
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fc0fcc3f0cf003f00fcccf0f3cfccc0f
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 10035909207
noncomputable def c553tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x310c0c4fcc03cf00ffc03c3000cc00000000c00c3003cc0
noncomputable def c553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc080c020f008fc020fc34300200cc4030d0cc34f002
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c553tll c553tlr
noncomputable def c553trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ccfcc3300cccc333300cfc0330c3083cc2030f8cc33
noncomputable def c553trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3cc00f3303cc30ff33cfc3f333ccfcf33f03cfcff3
noncomputable def c553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c553trl c553trr
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c553t⟩
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tll.values = true := by
  decide +kernel
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlr.values = true := by
  decide +kernel
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553trl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trl.values = true := by
  decide +kernel
theorem c553trr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trr.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c553trl c553trr (by decide +kernel) c553trl_closed c553trr_closed
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 10045509207
noncomputable def c554tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7fc000c4c31f3003c000000c03300fc0
noncomputable def c554tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08c02f008f023c37f0d3cc7f310c34002
noncomputable def c554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c554tll c554tlr
noncomputable def c554trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc033c0cc33300f8c3ef308fc2ff0bc3e
noncomputable def c554trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc33cccff33f30fc3cf3f3c03c0cf
noncomputable def c554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c554trl c554trr
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c554t⟩
theorem c554tll_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tll.values = true := by
  decide +kernel
theorem c554tlr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tlr.values = true := by
  decide +kernel
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c554tll c554tlr (by decide +kernel) c554tll_closed c554tlr_closed
theorem c554trl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554trl.values = true := by
  decide +kernel
theorem c554trr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554trr.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c554trl c554trr (by decide +kernel) c554trl_closed c554trr_closed
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 11264709207
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02330830d0008c023f0003100000c03300331
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f300cf0330ccf3f3
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 12544709227
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x8c020cc40cc00c430d00303c03f000c00000300330030c
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03f0f3cfcf30fccccc330ccc0333308fc2c0ccf33
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 12544709247
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf023308002003430d30080cc00c4cc000000c03f00331
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3f3333cccc3300cf0330ccf0f3
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 12544709287
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f08c020c340023c080cc00c4cc000000c03f00331
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3cf33c3cc333c0ccc33cccf3f3
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 12544709327
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0233080020cc430d3008fc003300c000003003300031
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3f3333cccc3300cf0330ccf0f3
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 12544709347
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc20c3400230080cc00c4cc000000c03f00331
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3f3333cccc3300cf0330ccf0f3
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 12544709367
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c08cc2300830d000830200c4fc00330cc000000c00f00331
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c3f3cfcf30f03cf3333cccc3300cf0330ccf0f3
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 12544709387
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc20c3400230080cc00c4cc000000c03f00331
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3f3333cccc3300cf0330ccf0f3
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 12544709487
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f080333c080023008cc20cc40fc00c4cc000000c03f0030d
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f30fc03cc0f3c3f0f3cfcf33330cc3333ccc00f
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 12544709527
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0233080020cc430d3008fc003f0cc000000c00f00031
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3f3333cccc3300cf0330ccf0f3
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 12544709567
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf08fc23c080023008cc20cc40fc00c4cc000000c03f0030d
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cfc03f30fc33cf33c3cc333c0ccc33cccf3f3
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 12544709587
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0233080020cc430d3008fc003f0cc000000c00f00031
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fcf3f3cc3f3333cccc3300cf0330ccf0f3
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 15104709207
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d00c373cc0000c40331cc3000cc00000330000c3003cc0
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc033330cccc03f0c3083cc20c0080c020f008c033
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
