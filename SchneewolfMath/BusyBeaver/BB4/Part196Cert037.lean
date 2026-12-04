import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2691M : Machine 4 := unpackMachine4 11717447217
noncomputable def c2691tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb674000f2e919b000ccc2b6740000e0800000653824674000143ad9d00039a941d00000e080000003281000000006033a500001804674000e6a74740000382
noncomputable def c2691tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xdd0403ceb2000183f36c8073aea3a0e000100f3a38000403b66c374330808c8073aea001001bb30800b0dd0cc2466c374330816c8073aea
noncomputable def c2691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3133984001218) c2691tll c2691tlr
noncomputable def c2691trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcdb201ba15c0003a10b5bb66a000dd3c08c806e85705b201ba15c16c806ed43cdb201bb50f36c8000d33000001ba07c0003a10b230232000f4ed19a800374f
noncomputable def c2691trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16c8190b6bcdb20642dad19b0dd0867b66c374219c08c8190b6bb674003219c0040dd086705b2e842d6f36cba10b5b4674003219c00b0dd0867
noncomputable def c2691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37776067419) c2691trl c2691trr
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538199) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdd000dc00300018000), (unpackWindows 14 3 5 0x2d9d233acdb20b6408cdb36466c005b47420e800119d1ce838000), c2691t⟩
theorem c2691tll_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tll.values = true := by
  decide +kernel
theorem c2691tlr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tlr.values = true := by
  decide +kernel
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3133984001218) c2691tll c2691tlr (by decide +kernel) c2691tll_closed c2691tlr_closed
theorem c2691trl_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691trl.values = true := by
  decide +kernel
theorem c2691trr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691trr.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37776067419) c2691trl c2691trr (by decide +kernel) c2691trl_closed c2691trr_closed
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538199) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 11720647217
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c3cb33203c83f2c0cb0f100c833100c003103c4332
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfcc3cc0f0c3cf0f003cf03330f003cc38003300f00f
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 11733463217
noncomputable def c2693tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc370f1003433100c0c3000c40f1
noncomputable def c2693tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f2c3c8332c334032c0cb332
noncomputable def c2693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2693tll c2693tlr
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cf0f333c30fc03cc0fcc3ccc3300cf03000cff2c03b30ec00c00f
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2693t⟩
theorem c2693tll_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tll.values = true := by
  decide +kernel
theorem c2693tlr_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tlr.values = true := by
  decide +kernel
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2693tll c2693tlr (by decide +kernel) c2693tll_closed c2693tlr_closed
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 11733471217
noncomputable def c2694tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c4cf10cc333000c303030c0f30
noncomputable def c2694tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b3f23fc800ecccb0f200cb0320cc83f2
noncomputable def c2694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2694tll c2694tlr
noncomputable def c2694trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc3cf38003cc3b0ce0f3b003
noncomputable def c2694trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3f30fc03cc0f0c3cf0f
noncomputable def c2694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2694trl c2694trr
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2694t⟩
theorem c2694tll_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tll.values = true := by
  decide +kernel
theorem c2694tlr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tlr.values = true := by
  decide +kernel
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2694tll c2694tlr (by decide +kernel) c2694tll_closed c2694tlr_closed
theorem c2694trl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694trl.values = true := by
  decide +kernel
theorem c2694trr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694trr.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2694trl c2694trr (by decide +kernel) c2694trl_closed c2694trr_closed
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 11733479217
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c3c8332ccc83f200c80cdc3340f100c0c30c3c7032
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfcc3cc0f0c3cf0f003cf03330f003cc38003300f00f
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 11733495217
noncomputable def c2696tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f133c733000c0c300cc0f30
noncomputable def c2696tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e0fcb3f23fcb33200cb0320ccb0f2
noncomputable def c2696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2696tll c2696tlr
noncomputable def c2696trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330c003c3383cecf3b003
noncomputable def c2696trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3f30fc03cc0f0c3cf0f
noncomputable def c2696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2696trl c2696trr
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2696t⟩
theorem c2696tll_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tll.values = true := by
  decide +kernel
theorem c2696tlr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tlr.values = true := by
  decide +kernel
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2696tll c2696tlr (by decide +kernel) c2696tll_closed c2696tlr_closed
theorem c2696trl_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696trl.values = true := by
  decide +kernel
theorem c2696trr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696trr.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2696trl c2696trr (by decide +kernel) c2696trl_closed c2696trr_closed
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 11733503217
noncomputable def c2697tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c73313cc40f1ccc0f3000c0c300cc0331
noncomputable def c2697tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb0f233c83f20ccb332c334032c0c80f2
noncomputable def c2697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2697tll c2697tlr
noncomputable def c2697trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f003300cf030f3b3cecc380cec338003
noncomputable def c2697trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30fc03cc0ff03cf0f
noncomputable def c2697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2697trl c2697trr
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2697t⟩
theorem c2697tll_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tll.values = true := by
  decide +kernel
theorem c2697tlr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tlr.values = true := by
  decide +kernel
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2697tll c2697tlr (by decide +kernel) c2697tll_closed c2697tlr_closed
theorem c2697trl_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697trl.values = true := by
  decide +kernel
theorem c2697trr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697trr.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2697trl c2697trr (by decide +kernel) c2697trl_closed c2697trr_closed
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 11733511217
noncomputable def c2698t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0c33cc00e0300c30c3003340332000c03030003c403f2
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2698t⟩
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698t.values = true := by
  decide +kernel
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 11733519217
noncomputable def c2699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03b3f23fcb0f2ccc80f20fcb032c334032c3c403030c00f10334332
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf3c3cccf0c3f00f303f30f330f3033c0cc03000f0030c0c00f
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2699t⟩
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tl.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 11733559217
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c3c8332ccc83f200c80fdc3f40f100c0c30c3c7032
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfcc3cc0f0c3cf0f003cf03330f003cc38003300f00f
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 11733575217
noncomputable def c2701tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c73f03fc00f1ccc0f3000c0c300cc03f0
noncomputable def c2701tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3c8032c0c8332c3f43fdcfc4ff103f73fd
noncomputable def c2701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2701tll c2701tlr
noncomputable def c2701trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0f3ce000f003cc3b0cecfc8ff2c0383ce
noncomputable def c2701trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cf0f333fccf303c30f3f0c00fc03f30f
noncomputable def c2701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c2701trl c2701trr
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2701t⟩
theorem c2701tll_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tll.values = true := by
  decide +kernel
theorem c2701tlr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tlr.values = true := by
  decide +kernel
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2701tll c2701tlr (by decide +kernel) c2701tll_closed c2701tlr_closed
theorem c2701trl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701trl.values = true := by
  decide +kernel
theorem c2701trr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701trr.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c2701trl c2701trr (by decide +kernel) c2701trl_closed c2701trr_closed
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 11733583217
noncomputable def c2702tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc70f133c43f1ccc0f3000c0c300cc00f1
noncomputable def c2702tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f20fcb3f2c0c833203f70fd00cb332
noncomputable def c2702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2702tll c2702tlr
noncomputable def c2702trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc3cf38003cc3b0ce0f3b003
noncomputable def c2702trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3f30fc03cc0f0c3cf0f
noncomputable def c2702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2702trl c2702trr
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2702t⟩
theorem c2702tll_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tll.values = true := by
  decide +kernel
theorem c2702tlr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tlr.values = true := by
  decide +kernel
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2702tll c2702tlr (by decide +kernel) c2702tll_closed c2702tlr_closed
theorem c2702trl_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702trl.values = true := by
  decide +kernel
theorem c2702trr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702trr.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2702trl c2702trr (by decide +kernel) c2702trl_closed c2702trr_closed
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 11733591217
noncomputable def c2703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c3c8332ccc83f200c80fdc3f40f100c0c30c3c7032
noncomputable def c2703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfcc3cc0f0c3cf0f003cf03330f003cc38003300f00f
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2703t⟩
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tl.values = true := by
  decide +kernel
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tr.values = true := by
  decide +kernel
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 11733599217
noncomputable def c2704tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f133c40fdccc0f3000c0c300cc00f1
noncomputable def c2704tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338ff2c03b30ec3c83f2c0c8332cccb3f2
noncomputable def c2704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2704tll c2704tlr
noncomputable def c2704trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3c00cc030f3b3ce000cf03
noncomputable def c2704trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3f30fc03cc0f0c3cf0f
noncomputable def c2704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2704trl c2704trr
noncomputable def c2704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2704tl c2704tr
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2704t⟩
theorem c2704tll_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tll.values = true := by
  decide +kernel
theorem c2704tlr_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tlr.values = true := by
  decide +kernel
theorem c2704tl_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2704tll c2704tlr (by decide +kernel) c2704tll_closed c2704tlr_closed
theorem c2704trl_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704trl.values = true := by
  decide +kernel
theorem c2704trr_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704trr.values = true := by
  decide +kernel
theorem c2704tr_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2704trl c2704trr (by decide +kernel) c2704trl_closed c2704trr_closed
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2704tl c2704tr (by decide +kernel) c2704tl_closed c2704tr_closed
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 11736647217
noncomputable def c2705tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203c70f100cb33100c0c310cc4f31
noncomputable def c2705tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03b3f23fc8cf2ccc80f2c3c83f2
noncomputable def c2705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2705tll c2705tlr
noncomputable def c2705trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf03330f003033b0ce000cc03
noncomputable def c2705trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f333f30f303fc0f0c3cf0f
noncomputable def c2705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2705trl c2705trr
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2705t⟩
theorem c2705tll_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tll.values = true := by
  decide +kernel
theorem c2705tlr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tlr.values = true := by
  decide +kernel
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2705tll c2705tlr (by decide +kernel) c2705tll_closed c2705tlr_closed
theorem c2705trl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705trl.values = true := by
  decide +kernel
theorem c2705trr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705trr.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2705trl c2705trr (by decide +kernel) c2705trl_closed c2705trr_closed
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 11749463217
noncomputable def c2706tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0cc40f1c3c4cf000c0c303cc0031
noncomputable def c2706tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c8332cccb3cd03370cd0f34032
noncomputable def c2706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2706tll c2706tlr
noncomputable def c2706trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03000f003300f03e0fcb3f23fcb33e
noncomputable def c2706trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cf0f333c30f003f00f303f30f
noncomputable def c2706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c2706trl c2706trr
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2706t⟩
theorem c2706tll_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tll.values = true := by
  decide +kernel
theorem c2706tlr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tlr.values = true := by
  decide +kernel
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2706tll c2706tlr (by decide +kernel) c2706tll_closed c2706tlr_closed
theorem c2706trl_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706trl.values = true := by
  decide +kernel
theorem c2706trr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706trr.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c2706trl c2706trr (by decide +kernel) c2706trl_closed c2706trr_closed
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 11749471217
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc8c3f230cc80332c0cc803f2c033700f1003373030000c03030003c4c0cd
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cfc0c3f30c300c3cc30fcf00ccc030f00c0c03c00f8c03ec300c30c3
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 11749479217
noncomputable def c2708tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3c40cdc334cf000c0c303cc00f1
noncomputable def c2708tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f20fcb33200cb0320cc80f2
noncomputable def c2708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2708tll c2708tlr
noncomputable def c2708trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30c0f3033c0f003c0fb33e000cc03
noncomputable def c2708trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333f30fc03cc0f0c3cf0f
noncomputable def c2708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2708trl c2708trr
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2708t⟩
theorem c2708tll_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tll.values = true := by
  decide +kernel
theorem c2708tlr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tlr.values = true := by
  decide +kernel
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2708tll c2708tlr (by decide +kernel) c2708tll_closed c2708tlr_closed
theorem c2708trl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708trl.values = true := by
  decide +kernel
theorem c2708trr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708trr.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2708trl c2708trr (by decide +kernel) c2708trl_closed c2708trr_closed
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 11749495217
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x40e978650010fa5e19519d0003a2d0000000ca040005e1728146754bbe8b73a5be977c0023201d2fa000052f0ba0000000006033a58000180ce963a5df0008cddf4be8
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8c8003d330233785f4cc000006c91f000e000d85c003de1761700010bb247d19d52f05de0000364900c004006ccca00010b94e0919d000058e00110bb33280005d92403
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xfa5c74bde17bbe801d297852ef85d801b00018000), (unpackWindows 4 3 5 0x467404640040000), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 11749511217
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33200cc833323ccc8c0cd000c33030003c7c0cd
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33ff0c300c3c30c3300fbc03e0300cf0c3
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 11749519217
noncomputable def c2711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e00cc8c0f200fc8c0cd000c33030003c4c032
noncomputable def c2711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf3003f300f00c3f3303cc00c0c030cc0c30c3
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2711t⟩
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711tl.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711tr.values = true := by
  decide +kernel
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 11749551217
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f430fdcc3f4f0fdfc0c000f1000c330303c0c0c0fd
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf0300c30c300c3cf03e00fc8c03ecc0fbf03e
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 11749559217
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcb332c3cb032cff40320ccb0fdc3c40fd33c003030c0f3003c43fd
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cf0f333c30fc03cc0fcc3ccc3300cf03000cff2c0fb33ec00c00f
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 11749591217
noncomputable def c2714tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc6f8000f7091bc000cdcac6f80000e08000006538246f8000163b1be0003aad41d00000e080000003281000000006037c5800018046f8000eab78740000382
noncomputable def c2714tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xdd2403df36000183f78d8075bf23a0e000100f7c38000403c6f0384b72808d8075bf2001001bb72800c0e12dca46f0384b72818d8075bf2
noncomputable def c2714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3417720278474) c2714tll c2714tlr
noncomputable def c2714trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xde3601c257c0004252c63c6ee000e15c08d807095f063601c257c18d8070e4bde3601c392f78d8000e33000001ba47c0004252c230236000f8ed1bb8003857
noncomputable def c2714trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18d8192c73de36064b1cd1bc0e1296fc6f0384a5bc08d8192c73c6f800325bc0040e1296f0637094b18f78dc252c6346f800325bc00c0e1296f
noncomputable def c2714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38053162083) c2714trl c2714trr
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538199) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x709007000dc00300018000), (unpackWindows 14 3 5 0x31be237cde360c6c08de37846f0006387420e80011be1ce838000), c2714t⟩
theorem c2714tll_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714tll.values = true := by
  decide +kernel
theorem c2714tlr_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714tlr.values = true := by
  decide +kernel
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3417720278474) c2714tll c2714tlr (by decide +kernel) c2714tll_closed c2714tlr_closed
theorem c2714trl_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714trl.values = true := by
  decide +kernel
theorem c2714trr_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714trr.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38053162083) c2714trl c2714trr (by decide +kernel) c2714trl_closed c2714trr_closed
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538199) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 11765463217
noncomputable def c2715tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc370f1003433100c0cf000c40f1
noncomputable def c2715tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb33203cb0320f373cd00c8332
noncomputable def c2715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2715tll c2715tlr
noncomputable def c2715trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f003300f33ecfc8ff2c0f8003
noncomputable def c2715trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cf0f333c30f003f00f303f30f
noncomputable def c2715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c2715trl c2715trr
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2715t⟩
theorem c2715tll_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tll.values = true := by
  decide +kernel
theorem c2715tlr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tlr.values = true := by
  decide +kernel
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2715tll c2715tlr (by decide +kernel) c2715tll_closed c2715tlr_closed
theorem c2715trl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715trl.values = true := by
  decide +kernel
theorem c2715trr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715trr.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c2715trl c2715trr (by decide +kernel) c2715trl_closed c2715trr_closed
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 11765471217
noncomputable def c2716tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1cfc0ff000c0cf00fc00f1
noncomputable def c2716tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f83f2cfc8ff20ccb332cf34032c0cb0f2
noncomputable def c2716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2716tll c2716tlr
noncomputable def c2716trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc3cff800303fb0fe0ffb003
noncomputable def c2716trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3f30fc03cc0f0c3cf0f
noncomputable def c2716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2716trl c2716trr
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2716t⟩
theorem c2716tll_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tll.values = true := by
  decide +kernel
theorem c2716tlr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tlr.values = true := by
  decide +kernel
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2716tll c2716tlr (by decide +kernel) c2716tll_closed c2716tlr_closed
theorem c2716trl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716trl.values = true := by
  decide +kernel
theorem c2716trr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716trr.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2716trl c2716trr (by decide +kernel) c2716trl_closed c2716trr_closed
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 11765479217
noncomputable def c2717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fb3f23fcb0f2ccc80f20fcb032cf34032c3c403033c00f10f34332
noncomputable def c2717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333f30f303c30f3c3c00f3c0ccc30c0c003c00cc03cc0f00f
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2717t⟩
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  decide +kernel
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 11765495217
noncomputable def c2718tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c73f03fc00f13cc0cf000c0330ccc03f0
noncomputable def c2718tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3c8032c0c8332c3343cdcfc4ff103373cd
noncomputable def c2718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2718tll c2718tlr
noncomputable def c2718trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0f3fe000f003ccfb0fecfc8ff2c0f83fe
noncomputable def c2718trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cf0f333fccf303c30f3f0c00fc03f30f
noncomputable def c2718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c2718trl c2718trr
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2718t⟩
theorem c2718tll_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tll.values = true := by
  decide +kernel
theorem c2718tlr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tlr.values = true := by
  decide +kernel
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2718tll c2718tlr (by decide +kernel) c2718tll_closed c2718tlr_closed
theorem c2718trl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718trl.values = true := by
  decide +kernel
theorem c2718trr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718trr.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c2718trl c2718trr (by decide +kernel) c2718trl_closed c2718trr_closed
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 11765503217
noncomputable def c2719tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f13cc40f1c3c4ff00cc43f000c0cf0cfc3331
noncomputable def c2719tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80f2c3c8cf2c0c83320f373cd00cb332
noncomputable def c2719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2719tll c2719tlr
noncomputable def c2719trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3c00cc033c0c3fecff80fec0fb33ec3f8003
noncomputable def c2719trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30fc03cc0ff03cf0f
noncomputable def c2719tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2719trl c2719trr
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2719t⟩
theorem c2719tll_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tll.values = true := by
  decide +kernel
theorem c2719tlr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tlr.values = true := by
  decide +kernel
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2719tll c2719tlr (by decide +kernel) c2719tll_closed c2719tlr_closed
theorem c2719trl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719trl.values = true := by
  decide +kernel
theorem c2719trr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719trr.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2719trl c2719trr (by decide +kernel) c2719trl_closed c2719trr_closed
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 11765511217
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc80fcd00cc80f320ffc000f1000c030f00cfc003cd
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf0cf0c3fc300c3c0c03303f8c3fe33ff830c3
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 11765519217
noncomputable def c2721tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320f373cd00c80f100c0cf03fc30f1
noncomputable def c2721tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe3fcb03eccf83f2ccc80f2c3cb3f2
noncomputable def c2721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2721tll c2721tlr
noncomputable def c2721trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0ccc33f0c303000f003300f303
noncomputable def c2721trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3cf0f303c30fcc3cccf
noncomputable def c2721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2721trl c2721trr
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2721t⟩
theorem c2721tll_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tll.values = true := by
  decide +kernel
theorem c2721tlr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tlr.values = true := by
  decide +kernel
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2721tll c2721tlr (by decide +kernel) c2721tll_closed c2721tlr_closed
theorem c2721trl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721trl.values = true := by
  decide +kernel
theorem c2721trr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721trr.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2721trl c2721trr (by decide +kernel) c2721trl_closed c2721trr_closed
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 11765559217
noncomputable def c2722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c3c8332ccc83f200c83fdcff40f100c0cf0c3c7032
noncomputable def c2722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfcc3cc0f0c3cf0f003cf03330f003ccf8003300f00f
noncomputable def c2722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2722tl c2722tr
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2722t⟩
theorem c2722tl_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tl.values = true := by
  decide +kernel
theorem c2722tr_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tr.values = true := by
  decide +kernel
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2722tl c2722tr (by decide +kernel) c2722tl_closed c2722tr_closed
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 11765575217
noncomputable def c2723tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1cfc0ff000c0cf00fc00f1
noncomputable def c2723tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3c83f2cfc8332cff4032c0cb332
noncomputable def c2723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2723tll c2723tlr
noncomputable def c2723trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc3cff8003ccfb0fe0ffb003
noncomputable def c2723trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3f30fc03cc0f0c3cf0f
noncomputable def c2723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2723trl c2723trr
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2723t⟩
theorem c2723tll_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tll.values = true := by
  decide +kernel
theorem c2723tlr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tlr.values = true := by
  decide +kernel
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2723tll c2723tlr (by decide +kernel) c2723tll_closed c2723tlr_closed
theorem c2723trl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723trl.values = true := by
  decide +kernel
theorem c2723trr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723trr.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2723trl c2723trr (by decide +kernel) c2723trl_closed c2723trr_closed
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 11765583217
noncomputable def c2724tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1cfc0ff000c0cf00fc00f1
noncomputable def c2724tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3c83f2cfc8332cff4032c0cb332
noncomputable def c2724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2724tll c2724tlr
noncomputable def c2724trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc3cff8003ccfb0fe0ffb003
noncomputable def c2724trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3f30fc03cc0f0c3cf0f
noncomputable def c2724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2724trl c2724trr
noncomputable def c2724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2724tl c2724tr
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2724t⟩
theorem c2724tll_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tll.values = true := by
  decide +kernel
theorem c2724tlr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tlr.values = true := by
  decide +kernel
theorem c2724tl_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2724tll c2724tlr (by decide +kernel) c2724tll_closed c2724tlr_closed
theorem c2724trl_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724trl.values = true := by
  decide +kernel
theorem c2724trr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724trr.values = true := by
  decide +kernel
theorem c2724tr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2724trl c2724trr (by decide +kernel) c2724trl_closed c2724trr_closed
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2724tl c2724tr (by decide +kernel) c2724tl_closed c2724tr_closed
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 11765591217
noncomputable def c2725tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83fdcff40f100c0cf03fc30f1
noncomputable def c2725tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf8ff2c0f83f20ccb332c3cb3f2
noncomputable def c2725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2725tll c2725tlr
noncomputable def c2725trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc33f0cc03cff8003c00cf03
noncomputable def c2725trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3cf0f303c30fcc3cccf
noncomputable def c2725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2725trl c2725trr
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2725t⟩
theorem c2725tll_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tll.values = true := by
  decide +kernel
theorem c2725tlr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tlr.values = true := by
  decide +kernel
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2725tll c2725tlr (by decide +kernel) c2725tll_closed c2725tlr_closed
theorem c2725trl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725trl.values = true := by
  decide +kernel
theorem c2725trr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725trr.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2725trl c2725trr (by decide +kernel) c2725trl_closed c2725trr_closed
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 11765599217
noncomputable def c2726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff10ff70f10fc73f1cfc0ff000c0cf00fc00f1
noncomputable def c2726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfb3f23fcb03ecccb0f200cb0320cc83f2
noncomputable def c2726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2726tll c2726tlr
noncomputable def c2726trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0cf03330c3c3000f003c3f83fecff8c03
noncomputable def c2726trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf0c3f30f003f00f303cf0f
noncomputable def c2726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c2726trl c2726trr
noncomputable def c2726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2726tl c2726tr
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2726t⟩
theorem c2726tll_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tll.values = true := by
  decide +kernel
theorem c2726tlr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tlr.values = true := by
  decide +kernel
theorem c2726tl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2726tll c2726tlr (by decide +kernel) c2726tll_closed c2726tlr_closed
theorem c2726trl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726trl.values = true := by
  decide +kernel
theorem c2726trr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726trr.values = true := by
  decide +kernel
theorem c2726tr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c2726trl c2726trr (by decide +kernel) c2726trl_closed c2726trr_closed
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2726tl c2726tr (by decide +kernel) c2726tl_closed c2726tr_closed
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 11768647217
noncomputable def c2727tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cfc4ff100c8cf100c00f1c3c43f1
noncomputable def c2727tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fb03eccfb3f2cccb0f20fc8ff2
noncomputable def c2727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2727tll c2727tlr
noncomputable def c2727trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc33f0cc03cff8003c00cf03
noncomputable def c2727trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3cf0f303c30fcc3cccf
noncomputable def c2727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2727trl c2727trr
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2727t⟩
theorem c2727tll_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tll.values = true := by
  decide +kernel
theorem c2727tlr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tlr.values = true := by
  decide +kernel
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2727tll c2727tlr (by decide +kernel) c2727tll_closed c2727tlr_closed
theorem c2727trl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727trl.values = true := by
  decide +kernel
theorem c2727trr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727trr.values = true := by
  decide +kernel
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2727trl c2727trr (by decide +kernel) c2727trl_closed c2727trr_closed
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 12226255277
noncomputable def c2728tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00c00c30f33000033000c3c0c03330000c03030cc0c33330
noncomputable def c2728tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccd0f33430cd033370ccd0033700cd30c3000f1c03c4c0cd
noncomputable def c2728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c2728tll c2728tlr
noncomputable def c2728trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033030cc0033c00ccc03300fcb03f2c00c800f2c03c8c3f2
noncomputable def c2728trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33f030f30c3c30cfc003c300f330cc3c330003c030f
noncomputable def c2728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199731) c2728trl c2728trr
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c2728t⟩
theorem c2728tll_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728tll.values = true := by
  decide +kernel
theorem c2728tlr_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728tlr.values = true := by
  decide +kernel
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c2728tll c2728tlr (by decide +kernel) c2728tll_closed c2728tlr_closed
theorem c2728trl_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728trl.values = true := by
  decide +kernel
theorem c2728trr_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728trr.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199731) c2728trl c2728trr (by decide +kernel) c2728trl_closed c2728trr_closed
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 12226255477
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33343032003c400cd3c334003cf00f3f030000c030300ccc0033c
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c30cf0c03f300f3c03c0c330003c00330c3c803f23c0cfc00f
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 12229471217
noncomputable def c2730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333c30e0fc800e00cc3f10fc00f13cc003030c033003c00cd
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2730t⟩
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  decide +kernel
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 12232671217
noncomputable def c2731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80f1033403100c0c303cc0331
noncomputable def c2731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30f3c3c00f003830e00ccc0f
noncomputable def c2731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2731tl c2731tr
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2731t⟩
theorem c2731tl_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tl.values = true := by
  decide +kernel
theorem c2731tr_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tr.values = true := by
  decide +kernel
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2731tl c2731tr (by decide +kernel) c2731tl_closed c2731tr_closed
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 12235871217
noncomputable def c2732tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdc0334f330003c700f13c0c03330000c03030cc0c33330
noncomputable def c2732tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2c0fcb0032003cb00f2333343ccd0c3340ccdc33340032
noncomputable def c2732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2732tll c2732tlr
noncomputable def c2732trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033030cc0033c00ccc03300c3b030e0003b000e30038c30e
noncomputable def c2732trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33f030f30c3c30cfc003c300f330cc3c330003c030f
noncomputable def c2732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199731) c2732trl c2732trr
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c2732t⟩
theorem c2732tll_closed : every (GhostNGram.checkLocal c2732M c2732S 2) c2732tll.values = true := by
  decide +kernel
theorem c2732tlr_closed : every (GhostNGram.checkLocal c2732M c2732S 2) c2732tlr.values = true := by
  decide +kernel
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 2) c2732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2732tll c2732tlr (by decide +kernel) c2732tll_closed c2732tlr_closed
theorem c2732trl_closed : every (GhostNGram.checkLocal c2732M c2732S 2) c2732trl.values = true := by
  decide +kernel
theorem c2732trr_closed : every (GhostNGram.checkLocal c2732M c2732S 2) c2732trr.values = true := by
  decide +kernel
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 2) c2732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199731) c2732trl c2732trr (by decide +kernel) c2732trl_closed c2732trr_closed
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 2) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 12264671217
noncomputable def c2733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3337300d0c33730cdcc0c400f1000c0f0300ccc030f1
noncomputable def c2733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cfcc0cc0c3300c3cc0fe00fc8c03e00cf803fe
noncomputable def c2733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2733tl c2733tr
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2733t⟩
theorem c2733tl_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tl.values = true := by
  decide +kernel
theorem c2733tr_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tr.values = true := by
  decide +kernel
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2733tl c2733tr (by decide +kernel) c2733tl_closed c2733tr_closed
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 12267871217
noncomputable def c2734tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c803f2033343032cc0c800f100337f030000c030300ccc0f0cd
noncomputable def c2734tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c30cf0c03f300f3c03c0c330003c0033f00f8033e3c0cfc00f
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c2734t⟩
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tl.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tr.values = true := by
  decide +kernel
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 12226311257
noncomputable def c2735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80cd03c70f10ccbf0cc0c4f3000c0c30f033331
noncomputable def c2735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0c3cf0ffc3c00f303c0333fcbff233cfc0f
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2735t⟩
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tl.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tr.values = true := by
  decide +kernel
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 12226311297
noncomputable def c2736tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc33f00cccc33300c000c330300ccc0f00c
noncomputable def c2736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc83332cccc80ccd003c4c0cdf03340332
noncomputable def c2736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2736tll c2736tlr
noncomputable def c2736trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cfc0f30c3cc0c3300fc8c033f00ccc0f3
noncomputable def c2736trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c030f0c33cfcf3333cfccf30f3cffcf3
noncomputable def c2736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c2736trl c2736trr
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2736t⟩
theorem c2736tll_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tll.values = true := by
  decide +kernel
theorem c2736tlr_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tlr.values = true := by
  decide +kernel
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2736tll c2736tlr (by decide +kernel) c2736tll_closed c2736tlr_closed
theorem c2736trl_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736trl.values = true := by
  decide +kernel
theorem c2736trr_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736trr.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c2736trl c2736trr (by decide +kernel) c2736trl_closed c2736trr_closed
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 12226311337
noncomputable def c2737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf33cc30f0fc80cd0cc8033fc30c0cf030f3000c0c3000300f1
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2737t⟩
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  decide +kernel
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 12226311397
noncomputable def c2738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf303c30f33cc3f200cc00f0337f0c03c4f3000c0c30f030332
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2738t⟩
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  decide +kernel
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 12226311537
noncomputable def c2739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc3c3c00c0c303cc3f3c
noncomputable def c2739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cff30c3cccf0fc80330fc40cd0cc8cf3
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2739t⟩
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tl.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tr.values = true := by
  decide +kernel
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 12226311597
noncomputable def c2740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333c0330cc83f233cff3c03c4f3000c0c30f0f00cd
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2740t⟩
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  decide +kernel
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 12226335277
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd033f730fd003c430fd3c3f4f00cfc033f030000c0f0300ccc0330c
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c30cf3003fc00fcc03cf033fc0cc3033303c803f2cc0cc0c33
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 12226335477
noncomputable def c2742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f40cfd003c400fd3c3f4303cfc0f3f030000c030300ccc0333c
noncomputable def c2742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c30cf0c03cf00ffc03ff033030cc03f2fc0c8f0f2000cc000f
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2742t⟩
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742tl.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742tr.values = true := by
  decide +kernel
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 12235943217
noncomputable def c2743tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf7333dfc3c700f13c3c4f03dfc0c4f330fccc03330000c0f030cccc000f1
noncomputable def c2743tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32c00c8fcfd0f3f73cfdff3f70cfd333f730fdfccf430fd033f7ccfd
noncomputable def c2743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2743tll c2743tlr
noncomputable def c2743trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf383033ccf3bf0ce0cf38f3cef033bc00e3033bc3f2c0fc8c3f2c0038f0ce
noncomputable def c2743trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33cc30f00c3f030ff0c3f3c333f0cfcc33c30cccc330f0cffc33
noncomputable def c2743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2743trl c2743trr
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2743t⟩
theorem c2743tll_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743tll.values = true := by
  decide +kernel
theorem c2743tlr_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743tlr.values = true := by
  decide +kernel
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2743tll c2743tlr (by decide +kernel) c2743tll_closed c2743tlr_closed
theorem c2743trl_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743trl.values = true := by
  decide +kernel
theorem c2743trr_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743trr.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2743trl c2743trr (by decide +kernel) c2743trl_closed c2743trr_closed
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 12251943217
noncomputable def c2744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f31f3c3ff0f0c4f3000c0c30f0c3f30
noncomputable def c2744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3df3c7ff130f4f3d
noncomputable def c2744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2744tll c2744tlr
noncomputable def c2744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c3800efff40320fc8c0e
noncomputable def c2744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ccc30f333c033f338fceff38c33
noncomputable def c2744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2744trl c2744trr
noncomputable def c2744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2744tl c2744tr
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2744t⟩
theorem c2744tll_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tll.values = true := by
  decide +kernel
theorem c2744tlr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tlr.values = true := by
  decide +kernel
theorem c2744tl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2744tll c2744tlr (by decide +kernel) c2744tll_closed c2744tlr_closed
theorem c2744trl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744trl.values = true := by
  decide +kernel
theorem c2744trr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744trr.values = true := by
  decide +kernel
theorem c2744tr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2744trl c2744trr (by decide +kernel) c2744trl_closed c2744trr_closed
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2744tl c2744tr (by decide +kernel) c2744tl_closed c2744tr_closed
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 12267943217
noncomputable def c2745tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f7f03d0ccf4f0fdfc0c400f1000c3f0300ccc0f0f1
noncomputable def c2745tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33ff033030cc030f3c3fbf0fefc0c803f2fc0f833fe
noncomputable def c2745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2745tl c2745tr
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2745t⟩
theorem c2745tl_closed : every (GhostNGram.checkLocal c2745M c2745S 2) c2745tl.values = true := by
  decide +kernel
theorem c2745tr_closed : every (GhostNGram.checkLocal c2745M c2745S 2) c2745tr.values = true := by
  decide +kernel
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 2) c2745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2745tl c2745tr (by decide +kernel) c2745tl_closed c2745tr_closed
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 12287143217
noncomputable def c2746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4cf000c0c303cc0ff0
noncomputable def c2746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7f3d30f7c3d3cf40fd
noncomputable def c2746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2746tll c2746tlr
noncomputable def c2746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff80330ccfcfefff43f233f8ffe
noncomputable def c2746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ff0ff03c30f3c3cccf
noncomputable def c2746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2746trl c2746trr
noncomputable def c2746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2746tl c2746tr
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2746t⟩
theorem c2746tll_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tll.values = true := by
  decide +kernel
theorem c2746tlr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tlr.values = true := by
  decide +kernel
theorem c2746tl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2746tll c2746tlr (by decide +kernel) c2746tll_closed c2746tlr_closed
theorem c2746trl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746trl.values = true := by
  decide +kernel
theorem c2746trr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746trr.values = true := by
  decide +kernel
theorem c2746tr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2746trl c2746trr (by decide +kernel) c2746trl_closed c2746trr_closed
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2746tl c2746tr (by decide +kernel) c2746tl_closed c2746tr_closed
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 12232751217
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fcb0f103f4cf2c0c733100c0c303cc00f1
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3cccf303fc0f3c38033003c30f
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 12235951217
noncomputable def c2748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f200fc80cfd3c3f7f0fdf00c800f10c3f7f030000c0f0300ccc330fd
noncomputable def c2748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c30cf3003fc00fcc03cf033fc0cc3033fc038330ecc0cc0c33
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2748t⟩
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tl.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tr.values = true := by
  decide +kernel
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 12251951217
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd00c80f103f4cfd3cc3f3000c0c30f0c3cf0
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333c03330ccf333c3bf0e0038c0ef03bcce
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 12264751217
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f7f03d3c3f7f0fdfc0c400f1000c3f0300ccc0f0f1
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33ff033030cc030f3c3fbf0fe00fcbf03e0ccf833fe
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 12267951217
noncomputable def c2751tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c8f0f2fc3f40cfd3c0c800f1003f7f030000c030300ccc0f0fd
noncomputable def c2751tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c30cf0c03cf00ffc03ff033030cc333e0c0fbf03e000cc000f
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2751t⟩
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tl.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tr.values = true := by
  decide +kernel
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 12226399237
noncomputable def c2752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3300c0c33ff00fc0ff00030cf0fcc00f00cc003030c3c303cc3cf0
noncomputable def c2752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f40fd0fc73f1c3f40f13f33fcc0f330cc3333ccccf330f1
noncomputable def c2752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2752tll c2752tlr
noncomputable def c2752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcff330fcf333f0cc3333ccf033ffc8033cfc8ffdfff43f23fc8c33
noncomputable def c2752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33ff0f333c3cfcc3fc0f0c3f00fffcc00f303cf0f
noncomputable def c2752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2752trl c2752trr
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2752t⟩
theorem c2752tll_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tll.values = true := by
  decide +kernel
theorem c2752tlr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tlr.values = true := by
  decide +kernel
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2752tll c2752tlr (by decide +kernel) c2752tll_closed c2752tlr_closed
theorem c2752trl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752trl.values = true := by
  decide +kernel
theorem c2752trr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752trr.values = true := by
  decide +kernel
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2752trl c2752trr (by decide +kernel) c2752trl_closed c2752trr_closed
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 12226399457
noncomputable def c2753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333c03303f43f20fcc0f1f0f4f3000c0c3033f3f3d
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2753t⟩
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  decide +kernel
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 12293447257
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43313cc403100c000c0c30c31
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30f3c3c00f0fc80ce00ccc0f
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 12293447277
noncomputable def c2755tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0310ccc4c30c0c0c7303130030030c000c0000cc0033030c
noncomputable def c2755tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f20033b00f200fcb03f2000cb00323ccc400f1c03c400f2
noncomputable def c2755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c2755tll c2755tlr
noncomputable def c2755trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033030cc0033c00ccc033c3338ccce3033830ce033383cce
noncomputable def c2755trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33f030f30c3c30cfc003c300f330cc3c330003c030f
noncomputable def c2755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199731) c2755trl c2755trr
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c2755t⟩
theorem c2755tll_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tll.values = true := by
  decide +kernel
theorem c2755tlr_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tlr.values = true := by
  decide +kernel
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c2755tll c2755tlr (by decide +kernel) c2755tll_closed c2755tlr_closed
theorem c2755trl_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755trl.values = true := by
  decide +kernel
theorem c2755trr_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755trr.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199731) c2755trl c2755trr (by decide +kernel) c2755trl_closed c2755trr_closed
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 12293447477
noncomputable def c2756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c803f2003c43032cc0c83031fc0c7c03c000c0003c00cf03331
noncomputable def c2756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c30cf0c03f300f3c03c0c330003c00333c3380cce3c0cfc00f
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c2756t⟩
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756tl.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756tr.values = true := by
  decide +kernel
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 12296655217
noncomputable def c2757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333c0ce0c343f200cc3f13cc40f10fc00300cc00f030c400d
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2757t⟩
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  decide +kernel
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 12299847217
noncomputable def c2758tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32c00c8f331003c700f13c0c43331000c03031cc0c73331
noncomputable def c2758tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30e00338c00e00c3b030e30fc8000ec03c803f2c0fcb000e
noncomputable def c2758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2758tll c2758tlr
noncomputable def c2758trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033030cc0033c00ccc033c3338ccce3033830ce033383cce
noncomputable def c2758trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33f030f30c3c30cfc003c300f330cc3c330003c030f
noncomputable def c2758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199731) c2758trl c2758trr
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c2758t⟩
theorem c2758tll_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tll.values = true := by
  decide +kernel
theorem c2758tlr_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tlr.values = true := by
  decide +kernel
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2758tll c2758tlr (by decide +kernel) c2758tll_closed c2758tlr_closed
theorem c2758trl_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758trl.values = true := by
  decide +kernel
theorem c2758trr_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758trr.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199731) c2758trl c2758trr (by decide +kernel) c2758trl_closed c2758trr_closed
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 12315855217
noncomputable def c2759tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30d3ffc4f00d3f3c400f13c3c4f3f10ccc7c3f0f3fc3c0f0000c3c030f33c03f31
noncomputable def c2759tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf00c3c30cf0c3cc33330fccc3cf30ff380cce0cf3803f2030c8033203c380c33
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2759t⟩
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 2) c2759tl.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 2) c2759tr.values = true := by
  decide +kernel
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 2) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 12325447257
noncomputable def c2760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fc8f3103c70f1c0c4c3100c0c0c3c33331
noncomputable def c2760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3cccf303fc0f03f8033003c30f
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2760t⟩
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  decide +kernel
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 12325447277
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fecc3f8c0f2003c7c03200fc8f031fc0c7f00c000c0f00c0cc303331
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c30cf3003fc00fcc03cf033fc0cc3033fc3f80cfecc0cc0c33
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 12325447477
noncomputable def c2762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c803f2003c4f032fc0c83031fc0c7f03c000c0303c0ccf03331
noncomputable def c2762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c30cf0c03cf00ffc03ff033030cc0cfe3c3fbf0fe000cc000f
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2762t⟩
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tl.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tr.values = true := by
  decide +kernel
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 12331847217
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f8333e3c3c803f20c0f800f13c0cbf031000c030310ccc7f032
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c30cf0c03cf00ffc03ff033030cc0cfe3c3fbf0fe000cc000f
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 12360647217
noncomputable def c2764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff2f3cbf3233c83f2f0cb0f130cb33100c303103c4f32
noncomputable def c2764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cf0ff03c30ffc3fcf3003fc33fc38033fcccc0f
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2764t⟩
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tl.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tr.values = true := by
  decide +kernel
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 12373447237
noncomputable def c2765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c303f0cfc0c0cccc00f000c30300cc30f0
noncomputable def c2765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbff130cbc32f3c43f1fc300f133c4ff1
noncomputable def c2765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2765tll c2765tlr
noncomputable def c2765trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33fcccfceff38033fc3bcce0fcbff2f0383ce
noncomputable def c2765trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff03c30fffcc00f303cf0f
noncomputable def c2765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2765trl c2765trr
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2765t⟩
theorem c2765tll_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tll.values = true := by
  decide +kernel
theorem c2765tlr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tlr.values = true := by
  decide +kernel
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2765tll c2765tlr (by decide +kernel) c2765tll_closed c2765tlr_closed
theorem c2765trl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765trl.values = true := by
  decide +kernel
theorem c2765trr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765trr.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2765trl c2765trr (by decide +kernel) c2765trl_closed c2765trr_closed
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 12373447337
noncomputable def c2766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fcbc323ccbf32f0300f100c000c3030c32
noncomputable def c2766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f333cc0ff03c30ffccfcf3fc38033f0cc00f
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2766t⟩
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tl.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tr.values = true := by
  decide +kernel
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 12373447377
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38c0ef3c8f32fcc83f230c80f100c8c0c00c000cf033c32
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0f333fc0f003cc0f0c3cf33fcccc33fc38033f0cfcf3
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 12373447457
noncomputable def c2768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf0c7f31f0f033c00c033030f0f3c
noncomputable def c2768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbf32f3c83f230cbc32f3c4ff1ffc4f32
noncomputable def c2768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2768tll c2768tlr
noncomputable def c2768trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc033f0cff330f38fcefc38ccef33bfce
noncomputable def c2768trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf0c3cf0f003cc0ff03ff0f
noncomputable def c2768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2768trl c2768trr
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2768t⟩
theorem c2768tll_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tll.values = true := by
  decide +kernel
theorem c2768tlr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tlr.values = true := by
  decide +kernel
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2768tll c2768tlr (by decide +kernel) c2768tll_closed c2768tlr_closed
theorem c2768trl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768trl.values = true := by
  decide +kernel
theorem c2768trr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768trr.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2768trl c2768trr (by decide +kernel) c2768trl_closed c2768trr_closed
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 12373447537
noncomputable def c2769tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfcf0f0f3c00c03f030f3f3c
noncomputable def c2769tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23ccbf32f3c8c32fff00f10fc7c32
noncomputable def c2769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2769tll c2769tlr
noncomputable def c2769trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cffcef03bf0ef338033
noncomputable def c2769trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c2769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2769trl c2769trr
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2769t⟩
theorem c2769tll_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tll.values = true := by
  decide +kernel
theorem c2769tlr_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tlr.values = true := by
  decide +kernel
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2769tll c2769tlr (by decide +kernel) c2769tll_closed c2769tlr_closed
theorem c2769trl_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769trl.values = true := by
  decide +kernel
theorem c2769trr_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769trr.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2769trl c2769trr (by decide +kernel) c2769trl_closed c2769trr_closed
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 12373447577
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f203cbcf23cc8c32f0cbf32fcf033c3cf0c3c00c0330f0f00f1
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf3c3ff0ff03c00f303c30ffccc033f0ccccefc380cef33bcf3
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 12389463217
noncomputable def c2771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d0c340f1c3c400df3c003100c3c30fcc0331
noncomputable def c2771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cbc323ccbf323f37fcdc334ccdf334c32
noncomputable def c2771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2771tll c2771tlr
noncomputable def c2771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33fccc033c0ccc33ffcbc3e0fcb3f23fcbf3e
noncomputable def c2771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3cccff03c30f003f00f303f30f
noncomputable def c2771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2771trl c2771trr
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2771t⟩
theorem c2771tll_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tll.values = true := by
  decide +kernel
theorem c2771tlr_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tlr.values = true := by
  decide +kernel
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2771tll c2771tlr (by decide +kernel) c2771tll_closed c2771tlr_closed
theorem c2771trl_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771trl.values = true := by
  decide +kernel
theorem c2771trr_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771trr.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2771trl c2771trr (by decide +kernel) c2771trl_closed c2771trr_closed
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
