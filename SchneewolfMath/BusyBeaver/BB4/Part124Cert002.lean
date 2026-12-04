import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part124
noncomputable def c296M : Machine 4 := unpackMachine4 1791177217
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c80f3d003c83fc10330433c100cf400c133fc00301333c00030300c0c0f030fc030c1
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f0c03c330f0cf0c30c30330c3fc333ff8ccfe30ff80f3e300f8033e303f800c3
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 1791185217
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3d003c83fc10c30433c100cf4cff000c04c0f0000c0c03030fc000c1
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f0cf0c3fc30c03ccffe0030cc0fe000f8c03e30ff830c3
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 1791193217
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf400f20ff0430c10cf04033d00c04c3f033fc0c0f0000c0c030333c000c1
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f0ff0c0cc30cf0c300f0030cc3fe33ff8c0fe000f8c03e333f830c3
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 3071049217
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340c1c30730100c30010c04f01
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0c3c30c03e00c80f2c3c8c03
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 3071089217
noncomputable def c300tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04f30c00433000c303030c3330
noncomputable def c300tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3700d0c34cc13c040c1c30400d
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c300tll c300tlr
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303c0c3300cf03c30c33e00fb03e03cb0cd00c8332c3cb33e
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c300t⟩
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tll.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tlr.values = true := by
  decide +kernel
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 3071169217
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33013c04ff0c00430133c03f000c00f0c3c33f0
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff433dccf70fd3f0403dc3043c1cf0703d
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecff833e03fb0fe0fcb3f20cc80f2c3c803e
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cfc3303cf0f330c3c33c0c0c3c30f3c3
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 4351089217
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3700d0c34cc103070c100373013cc03010cc0030c0c0c30ccc0f01
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303c0c3300cf03c30c33e00fb03e03cb0cdc0cb332c3cb33e
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 4351169217
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf010304ff00c0730133c03f000c00f0c3c33f0
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032cccb33d0ff73fd00f703d0f073c13f0433d
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecffb33e03fb0fe00fb03ec3c83f2cfc833e
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cfc3303cf0f330c3c33c0c0c3c30f3c3
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 5631089217
noncomputable def c304tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33013cc0c010c0433000c303030c3330
noncomputable def c304tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33430dcc3400d03070c1330700d
noncomputable def c304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c304tll c304tlr
noncomputable def c304trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb03e0cfb0f2c0cb33203c803e
noncomputable def c304trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ccc3303c0c3300f3033c0f0c3
noncomputable def c304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c304trl c304trr
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c304t⟩
theorem c304tll_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tll.values = true := by
  decide +kernel
theorem c304tlr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tlr.values = true := by
  decide +kernel
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c304tll c304tlr (by decide +kernel) c304tll_closed c304tlr_closed
theorem c304trl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trl.values = true := by
  decide +kernel
theorem c304trr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trr.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c304trl c304trr (by decide +kernel) c304trl_closed c304trr_closed
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 5631169217
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13c040c10c0700130073013fc03f0cfc30f000c00f033c0001
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f203cb0f20cc8032c0cb3320ff433dccf403dcf04fc1c0f73fd
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c305tll c305tlr
noncomputable def c305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3cc0cc030c0cf03000c3fecff80fe00f833ec3fb003
noncomputable def c305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcf0cfc3c03cf0f
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305trl.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305trr.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 8191041237
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e030c0c100c000c0c040f2
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 8191041337
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e030c0c100c000c0c040f2
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 8191041537
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203043c103c833c00c00f000f0301
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0c30cf80fe0ff83c3
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 8191041557
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e030c0c100c003c0c040f2
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 8191041577
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e030c0c100c003c0c040f2
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 8191041597
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e030c0c100c003c0c040f2
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 10751041217
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00f80c303040300c040f2
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 14591057217
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd3c040c1c30430100c3c300007301
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300c0c3c30f0f2333403203c803e
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 14591065217
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cc3f00fb03e030c30d333430100c3c3003040f2
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 14591073217
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3c040c1c30430100c0c30f0c3301
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc30c03fc0fc03e33340f2c3c80c3
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 14591097217
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30c0fc003e00cc800f20030c00c100c340c01000c0f03000c0430cd
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 14591105217
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3403010030430cd3f3c0f3f0000c0f0303c3c0fff0
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc0cc30c0fc333f00cf80f3e003c80cf2000f800c3
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 14591113217
noncomputable def c318tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc033f03cfc03ff03fcc030f0000c0f0303f0c03cf0
noncomputable def c318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3430cd0f33403cd000340c0d030040301003040f0d
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c318tll c318tlr
noncomputable def c318trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c0c3e0000c3003003c80cf2000c80c3203cc8003e
noncomputable def c318trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc3c3f00cfc0f3f0cf0c3fc303c0c3f030030c303f
noncomputable def c318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c318trl c318trr
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c318t⟩
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tll.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlr.values = true := by
  decide +kernel
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318trl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trl.values = true := by
  decide +kernel
theorem c318trr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trr.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c318trl c318trr (by decide +kernel) c318trl_closed c318trr_closed
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 14591137217
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f4f01fc040c1f00430100c3c303007301
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c330fc03e300c0c3c0c80f2f0f4cfdf3f70f2
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 14591153217
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0f200f80c30304cfd00c3c300c07cfd
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 15871049217
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdfc040c1c30730100c3c010c04f01
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0c3c30c03ec0c80f2c3c8c03
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 20991041237
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c803e030c30100c000c03300c1
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 20991041277
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e030c0c100c00cc0c040f2
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 20991041297
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80c10f040f203303cc00c00f00fc0301
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0f0c03f03f83fe030cc3f
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 20991041337
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc03e0cf80c30c040c100c033003300f2
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 20991041357
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e030c0c100c00cc0c040f2
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 20991041477
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f83c103c83f20ff030100c03f003f00c1
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff030c3c333f83fe3ff8c3f
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 20991041497
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e030c0c100c00fc0c040f2
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 20991041537
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80c10f043fc00c03f003f0301
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0c300f80fe0ff83c3
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 20991041557
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0c303f83fe0f0c3f20f040f20c0403003f03fc030403e
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 20991041577
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff00f80c330fc0c103c83fc00c00fc0c043f2
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 20991041597
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c300f80c330fc0c103c83fc00c00fc0c043f2
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 23551041217
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c30ff80c330fc3f200f80c100c030103c80fe
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 24831041217
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0f0cc3f33fc3f200f80c100c030103c80c3
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 573121217
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3e030c0300304302
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 574569257
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30f3433200f80c100c0cf0033000d
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 574569277
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c33200f80c100c0cf003303cd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 574569457
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc343fc10c03430c1033f000c10cf04cff00f3c0c3f00c3c00030300c0c0f0333c000fc
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc30330c33c30030cc3fe33ff830c3303f8033e03cf8003e00f340332300f8ccfe
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 574577217
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80c30f340320cc80c10034cf000c0c3000040cd
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 3134593217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030c00f00f80320cc800303340c10034cf000c0c3000043cd
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 4414593217
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e030c3cd00c0cf00304332
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 15934593217
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf373cdc334c0d0334ccd0307cf03007c3000c0c3033c30c1
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f030f0c3c0fcf3200f8332c0c8c32cccb003
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 17214593217
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00f8c3e030c3cd00c0cf00304332
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 574617237
noncomputable def c344tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f3003c033000c303030c3330
noncomputable def c344tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303000cc030ff0f3c03f0cfc3ff0
noncomputable def c344tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3312) c344tlll c344tllr
noncomputable def c344tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc304f010304301c004c01cc04fcc0f333ccc33330c3c300cc3330001
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c344tll c344tlr
noncomputable def c344trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cb3323ccb0323f340320cc83cd03370cd0c343c1cf04fc1cc373cd
noncomputable def c344trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0c3cff80c3330f0feccf80fec0f83f2cfc803e0cf83fe
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c344t⟩
theorem c344tlll_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tlll.values = true := by
  decide +kernel
theorem c344tllr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tllr.values = true := by
  decide +kernel
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3312) c344tlll c344tllr (by decide +kernel) c344tlll_closed c344tllr_closed
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tlr.values = true := by
  decide +kernel
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344trl.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344trr.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 574617257
noncomputable def c345tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f33ff03030f0c33c3cf000c0c303cc0ff0
noncomputable def c345tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc370c1cf0700dcc04f01c004c010c040c1
noncomputable def c345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c345tll c345tlr
noncomputable def c345trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3203cb0320ccb332cf34fcd03370cd0f34032
noncomputable def c345trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c30cf80fe0fcb3f200f83fe
noncomputable def c345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c345trl c345trr
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c345t⟩
theorem c345tll_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tll.values = true := by
  decide +kernel
theorem c345tlr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tlr.values = true := by
  decide +kernel
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c345tll c345tlr (by decide +kernel) c345tll_closed c345tlr_closed
theorem c345trl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trl.values = true := by
  decide +kernel
theorem c345trr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trr.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c345trl c345trr (by decide +kernel) c345trl_closed c345trr_closed
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 574617277
noncomputable def c346tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f33ff03030f0c33c3cf000c0c303cc0ff0
noncomputable def c346tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370c10c3730dcc04f01c004c010c040c1
noncomputable def c346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c346tll c346tlr
noncomputable def c346trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fcb3323cc80f200cb0320f373cd3f34332
noncomputable def c346trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c0c3c30ccc3ccfb0fe00fb03e0cfb3fe
noncomputable def c346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c346trl c346trr
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c346t⟩
theorem c346tll_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tll.values = true := by
  decide +kernel
theorem c346tlr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tlr.values = true := by
  decide +kernel
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c346tll c346tlr (by decide +kernel) c346tll_closed c346tlr_closed
theorem c346trl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346trl.values = true := by
  decide +kernel
theorem c346trr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346trr.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c346trl c346trr (by decide +kernel) c346trl_closed c346trr_closed
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 574617457
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304000d3cc04f00100c040f010c3f0303ccc0f33030000c030300c3c00001
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf800c3f03c80332003c803f2000cbc0cd00f34f00d0c037300d00337c032
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 574649237
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf3300c1c30700c00c0cf0f3c0ccc
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3fcc803e030f3323ff7ffd0cc8f32
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 574649257
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fdc0040c1c304c0c3330cf000c0c30f3c3ccc
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c33ccbf3200f80320cc8ffd0ff73fdfff7332
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 574649277
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3c0f833eccf83fd0cc8ccc00c0cf0030403e
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 574649457
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fd0307cfcf0070c1f0f3cf030f3c3000c0c3033c0cfc
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3fccb3323cc803ec0c8ffdfff43fd33f7cfdcff4332
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 574657217
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c010304cf000c0c30f3c30c1
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c33ccbf3200fb0320cc8ffd0ff73fdfff7332
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 3134665217
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32cff4ffd33f40fdc3f43fd00f40c1c304cf000c3c30f3c303d
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33f0c3033cccff3fbc3e33f803eccc8f3230f80c3
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 15934665217
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40c100c3c3033c3c3d
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfff3fccfe0cc803ef0f80c3
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 3134673217
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8332ccc8ffd0ff73fdfff433d00f703d030403033c3cf0c30733d
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fcc3c30ccc3033cf03fcf8c03ccf803ec0f833e3cf80c3
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 4414673217
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cccf0cfb33e030c33200f80c100c0cf00ff703e
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 15934673217
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff00cc3ef0f80c30ccbc3d0ff40c100c0cf030f403e
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 17214673217
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00fbc3e030c3fd00c0cf00304332
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 574705237
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3fd00ff703fd00304f3ccfcf3300c10cf30c0ccf033330f0000c030f0c003333cc
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300c3000f800c33ffc83ff2cffcbfff233fc80ff2c3fc8c33200ccb0332f0ccbcff2
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 574705257
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3333cccc330f0ccfc330f00cfc03030f0000c03030cc3c030cc
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fdc0ff700fd303f7c0fd300f7c03df000400c1c030400fd
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f2f0fc8f0f2fc3c803f2f0cc830f2c00c80332c0ccb30f2
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c030cfff2fffc8003e03fcb0ff2ccfc8f3f2fcfcbcff2
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 574705277
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203043fd0cc8ccc00c0cf03fc0fcc
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f0fec0f833eccfb3fe
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 574721217
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c33eccf80c30cc803e00c00c1330703e
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 1854881257
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c32f0c833203070c100c300c0004032
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf030f0c3333c03efcc8cf2f3cbc3e
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 1854881457
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c32f0c833203070c100c303c3007032
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf030f0c3333c03efcc8cf2f3cbc3e
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 3134889217
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0c3333fc3ef3c803e030ff32ccc8f32c03403003070c10cc8cf2
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 3134929217
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccffcf80c3f0f8cf200f833e033700dcc3433000c0c300304332
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 3135009217
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd0ccb03dc3f43fd3fc00c100c0cf00fc03c1
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fffe030c3c303fbcfe3fc803ef0f83fe
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 8254881237
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f0433233c830c00c00f00fc00c1
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c3c3333c3fef0f80fef3fbffe
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 8254881257
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00fbc3e030c33200c030c0304cf2
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 8254881277
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0c3033cf3ef0f833efcf803e03c8cf203040300cc030c0cc8c3e
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 8254881297
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00fbc3e030c33200c030c0304cf2
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 8254881337
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333fc3e0cfbf3e0cc8cf200c030c030403e
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 8254881357
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c003e3c0f800c3003040332000c0030c0300430f2
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 8254881377
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc803230cbc323c33f0c00c03300c300c1
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cf30fbc3e33cbcf200f833e
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 8254881397
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3323cc8c320304032f0c830c3c30c0c00c000cf033f0c
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f030c00ff03c33efcf803e33cbcf2f0f8003
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 8254881457
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf030ccc3ccfbc3e0cfbf3e00f833233c80c100c033c330703e
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 8254881477
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00fbc3e030c33200c033c0304cf2
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 8254881497
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cccf0cfbf3e030ccf200f80c100c033c0ccbc3e
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 8254881537
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fc803e03043c100c00f00cf0332
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c3c3333c3fefcf80fef3fbffe
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 8254881557
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333fc3e0cfbf3e0cc8cf200c033c030403e
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 8254881577
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0c3033cf3ef0f833efcf803e03c8cf203040300cc033c0cc8c3e
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 8254881597
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333fc3e0cfbf3e0cc8cf200c033c030403e
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 9534929217
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333fc3e0cfbf3e0cc8cf200c00c10c3403e
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 9535009217
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fc803e0f0433d00c00f00304332
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c3c3333c3fefcf80fef3fbffe
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 14654881257
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c32f0c833203070c100c3c0cc004032
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff030f0c333fc03efcc8cf2f3cbc3e
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 14654881297
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff00300fbc3e030fc320cc80c100c3c0c30c8cf2
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 14654881337
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333fccf200fbc3ef0300c100c000c3030332
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 14654881457
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c32f0c833203070c100c3c3cf007032
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff030f0c333fc03efcc8cf2f3cbc3e
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 14654881497
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff030fc3ef00c0ff00f833233cbc3c00c0c3c0304c3e
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 14654881537
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c10cc8ffcfff00c133f3cfc00c03f0f0f03fc
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffe030c3c303fbcfe3fc803ef0f83fe
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 15934889217
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x304f0c1f0fc0cff0f3fc0ccf0f33c0c0f0000c3c030f03c0c3f0
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c8003e3fc3403320c3c8330d3cc34ffc13cf043fc13c0343f0d
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffbc3fef03f8ccfef33f83f3e3fcf8f33e3c0f8333e03cf8c0fe
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff0f3fc3fc33ff0c30ff0330c33c3f3ff800c33c30cf3c3
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 21054881237
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333fccf200fbc3e0f300c100c000c0330332
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 21054881277
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333ffffef3f83fe030fc3e3fc803e0cc80300f300c133c80fe
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 21054881297
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fc803e03043c100c03f00f30332
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc0c3f3f83fefff83c3
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 21054881337
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0c333ffcfe0cfbf3efff803e33c8ff203040300cc03cc0ccbc3e
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 21054881357
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f83f203c8cf23fc80c10f043cc00c03f00c04332
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0f0c0ff33fcffefffbcfe03f8cfe0ff80c3
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 21054881377
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef0fbcfe030ccf23fc80c100c03cc0cc803e
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 21054881397
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c00f00333ccc
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3c833200c8c32f0c8f32
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3f83fefffbf3e00fbc3e0cf80fe
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f0f0c33f3cfccff
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 21054881477
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fc803e03043c100c03f00ff0332
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3c333fc3ff3ffbffe33fbcfe0ff80c3
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 21054881497
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00fbc3e030c33200c03fc0304cf2
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 21054881537
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0cc8cf23fc80c100c03f00ff03c1
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333ffffe03fbcfe0ff80c3
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 21054881557
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8cf23fc83c100c03fc0304332
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333ffffe03fbcfe0ff80c3
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 21054881577
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ef0f8cf20fc8ff203043c100c03f00ff0332
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3c333fc3ff3ffbffe33fbcfe0ff80c3
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 21054881597
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff030fcfefff83c300f8cf23fc80c100c03fc0ccbc3e
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 22334929217
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0c333ffcfe0cfbf3efff803e33c8ff20f340300cc00c10ccbc3e
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 22335009217
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0cc8cf23fc83c100c03f003043fd
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333ffffe03fbcfe0ff80c3
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 765489257
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330c3cc30300ccc030330cc0cc0c330000c0303000cc3c330
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc1cf3070cc133307ccc130307c0c13000400c1c03040cc1
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33e000cc033ec0cf8c33ec0008003eff30400cdc0337003e
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3cfccf30f3cf3cf3033cf0cf3c03ccc0f3f03ccccf3
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 765505257
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303ccf020c0b30200fb0cdc3040cdc00403030c0c0c0304002
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 765569257
noncomputable def c409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c0c3033c33f0
noncomputable def c409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1ff330010f333cc3f300c1
noncomputable def c409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c409tll c409tlr
noncomputable def c409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbffd000803e0ff73fdc0f40fdc3f4ffd
noncomputable def c409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0f30ffb3fe00cf0f3
noncomputable def c409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c409trl c409trr
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tll_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tll.values = true := by
  decide +kernel
theorem c409tlr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tlr.values = true := by
  decide +kernel
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c409tll c409tlr (by decide +kernel) c409tll_closed c409tlr_closed
theorem c409trl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trl.values = true := by
  decide +kernel
theorem c409trr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trr.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c409trl c409trr (by decide +kernel) c409trl_closed c409trr_closed
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 765577257
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f4fc1ff043c13307cc1cf040c1f333001f03003030c0c0c33330c1
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3cf0f333cc3f300cc0fec3f803ec3f4002c0f80f3
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 765593257
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f700103070c1f030ccc00c0c303033ccc
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f3000803e00cccf3
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 765761257
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cf03e000803e03cccc103070c1f030030c0c0c0cc007cc1
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 766081257
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300083002000f800c1000c0300c300070002
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 766393257
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd03070c1c0f4cccf330c0c00c0c30f033001
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f300f8033c0cccf3
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 766625257
noncomputable def c415tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13ca8077e348f2a01df8d23ca8000e344f2a000f8d23ca8003e34e55e000eea000a8000e34000000006038438000180e55e0002ea13ca8000e34
noncomputable def c415tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23188efae7c00137beb9f00048efae7c02623beb9f13188efae7c02620beb9f131882fae7c055e01defa39578077be800120beb9f231882fae7c
noncomputable def c415tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3009027259368) c415tlll c415tllr
noncomputable def c415tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13ca8077d3d8f2a01df4f6bc20003d1d4f2a005f4f63ca8017d3de578000080400000032014c637beb9f2318defae7c0578000080795e000050d
noncomputable def c415tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c7801df1a531e0017c698c78005f1a409e0077c69e57801df53795e000355d4f2a3bdf4f63ca8ef7d3d057801df53409e0017c69
noncomputable def c415tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2834267453) c415tlrl c415tlrr
noncomputable def c415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41036000892) c415tll c415tlr
noncomputable def c415trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x231e02fafd602783bebf5b95e007a99202780bebf5931e02fafd6af080000e08002000068e02783bdf1a531e0ef7c698c783bdf1a415e007a992
noncomputable def c415trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4f3001ddb7a3cc00006de4f30000db7a3cc00036de4c797bebf5a31e5efafd68c783bebf580005efafd602797bebf593cc00006de
noncomputable def c415trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313738829782) c415trll c415trlr
noncomputable def c415trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9e000dae34c780036b8e3ca8efa7f200017d7d20c000000da938f2a01a9fc800a8efa7f24f2a0029fca3ca800a7f24f2a01a9fc93ca8efa7f2
noncomputable def c415trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c637d7e3cc004df5f8f302637d7e3cd318df5f8f302783bb6b8d31e0eedae3027801b6b8d31e006dae38c7801b6b8e31e0eedae3
noncomputable def c415trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2413234805475) c415trrl c415trrr
noncomputable def c415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2459943007966) c415trl c415trr
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2413235240041) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbdf43be817d0ef700ee005c0018000), (unpackWindows 14 3 5 0x395e02bc8c7898f009e47954f2a0056318a63102620026bc20000), c415t⟩
theorem c415tlll_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlll.values = true := by
  decide +kernel
theorem c415tllr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tllr.values = true := by
  decide +kernel
theorem c415tll_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3009027259368) c415tlll c415tllr (by decide +kernel) c415tlll_closed c415tllr_closed
theorem c415tlrl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlrl.values = true := by
  decide +kernel
theorem c415tlrr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlrr.values = true := by
  decide +kernel
theorem c415tlr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2834267453) c415tlrl c415tlrr (by decide +kernel) c415tlrl_closed c415tlrr_closed
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41036000892) c415tll c415tlr (by decide +kernel) c415tll_closed c415tlr_closed
theorem c415trll_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trll.values = true := by
  decide +kernel
theorem c415trlr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trlr.values = true := by
  decide +kernel
theorem c415trl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313738829782) c415trll c415trlr (by decide +kernel) c415trll_closed c415trlr_closed
theorem c415trrl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trrl.values = true := by
  decide +kernel
theorem c415trrr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trrr.values = true := by
  decide +kernel
theorem c415trr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2413234805475) c415trrl c415trrr (by decide +kernel) c415trrl_closed c415trrr_closed
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2459943007966) c415trl c415trr (by decide +kernel) c415trl_closed c415trr_closed
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2413235240041) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 766705257
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f700103070c1f030ccc00c0c303033ccc
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfff200f80f30fcb3f200c8cf2f3c8ff2
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 766713257
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f700103070c1f030ccc00c0c303033ccc
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf300c803e03cfcf3
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 767089257
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300f8ccd00c8c33030730cc004c0c00c3c300c330c1
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 767097257
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc01003040c01c3004cc013c030c001000c0f0300c033c001
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f30c3cc003e0c0cc00f3c00c8033200c37030d0c3370332
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3c3f0cc00), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 767105257
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc33330c3cc33300c000c0f0300c030330c
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfb30cdc00cbc0c10030700c13030430cd
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc00f3c03cfc33e00cfb033e30cf83033
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cf3cf33f3cfccf3033cf0cf3333cc3cf3
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 767169257
noncomputable def c421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c0040c1cf30fccff330c1
noncomputable def c421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c421tll c421tlr
noncomputable def c421trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff4032f3f43fd03f70fd33f73fd
noncomputable def c421trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff330cc0f3c3f83fecffb0f3
noncomputable def c421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c421trl c421trr
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c421t⟩
theorem c421tll_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tll.values = true := by
  decide +kernel
theorem c421tlr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tlr.values = true := by
  decide +kernel
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c421tll c421tlr (by decide +kernel) c421tll_closed c421tlr_closed
theorem c421trl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421trl.values = true := by
  decide +kernel
theorem c421trr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421trr.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c421trl c421trr (by decide +kernel) c421trl_closed c421trr_closed
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 767177257
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304fccff33001f030ccc00c3c303033ccc
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdff0703dc3f73c13307cc10f04fc1
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb03e03fb0fefff40320ff73fd3ff403e
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 767425257
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf04000d3000400c100f0400cc0c330c0f0000c000f00c030f0cc
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfcc00fe303f800f30c0c8f032f00340032c00c8003e
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 767465257
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c30700103043c133300ccc3330f000c00f03033ccc
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303cf0f3cfcc03e03f803200f703d30cb0fe
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 767505257
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fdf00f4c0fd0cf04c001003040fc103f30f0cc0cf300ff0000c0c0f00c0303fcc
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc0ff303ff8c0fe00ff800f30ffc833f203fcb003203ff4cffd3c3c8003e
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 767513257
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f070c1c0040c10f07c0c33330f000c00f03033ccc
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcf0fe03cc03ec0f403203fb0f3
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 767689257
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x27403c70d70fd00f1c350000000c80413d0000201b4f4000080758b0000c1d001278b75d13ac0007b447eb0001ed100098000d2c0000000060316c0000180c5a600034b35879e2dd74
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4eb116f5f6dfac45bd7db0000002e64f16980f16ea000116f520f58b000b9d3d62c78b7b3ad3d0007892000078b7b3b16a000058e9e880000e08002000058e04f4001e24800980f16ea
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3679444810337) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278b40038000), (unpackWindows 12 3 5 0xb4f409eb0fd013a7eb09d6358b62d30027ac3c0048000), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3679444810337) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part124
