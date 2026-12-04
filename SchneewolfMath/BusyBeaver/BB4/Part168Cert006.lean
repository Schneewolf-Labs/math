import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c362M : Machine 4 := unpackMachine4 711421397
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c0ccc0f330300303c30000c030303c0c0fc30
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4033130cc40c3100c30c30c300c4cc31
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c362tll c362tlr
noncomputable def c362trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c2cf0083302ccc083ccd0033430cd033373002
noncomputable def c362trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3033030cc3c0e0f30b3cc20c0380033
noncomputable def c362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c362trl c362trr
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362trl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362trl.values = true := by
  decide +kernel
theorem c362trr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362trr.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c362trl c362trr (by decide +kernel) c362trl_closed c362trr_closed
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 711429397
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf30020c038030e300c400f1000c0f0303003030cd
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 711469397
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1c3c400c00c0c30f0c300c
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330ccc0e33f7cfd300bc0e
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 711493397
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc403cc300c400f103fc03ff0000c0f0300cfc0c00c
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc33ce0ff38303333ff730020c3f4c3fd03ff4300e
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 711501397
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c400c00c0c30f0c300c
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f4ff1f3c43f1cfc7ff1
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c366tll c366tlr
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cffcef338fce00cfc0e3008c0e3ff7cfd0ff73fdfff4cce
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 711509397
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c33c30030c3fcc0c00c30c300f300fcc03330000c0f0303ccc33f30
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fd033f700fd33cf400fd0c3f4c3f1300f40cf1003c4c0f1333c4c33d
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c20c038c3c2cf30803c20cf0830c2cc30b3cfd333f43cfdcc0083cc2
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c33cf0cf303330f383033030cf30cecf3383f0e0cc3b330ecfc3803ce
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199933) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199933) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 8455365397
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c4c0310c0c4300c000c0000c30030f00c
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c30330003c300ecc008f002fc0080033
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 11015365397
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c0310c0c4f0310c030f00c000c0000c300300031
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00330c0cc000ffc008000e0c00b30023c008300e
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 4679365397
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330003f30023c008300e300c400f1000c0c00c0c0300002
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 8519365397
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf0020c0383033300c400f1000c0c00c0c0333002
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 9799365397
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc33003c033300bc02303b033
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 11079365397
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330003f30023c008300e300c400f1000c0c00c0c0300002
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 22599365397
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0020c0383033300c400f1000c0c00c0c0333002
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 23879365397
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0300c0c330303c0c30030300c000c0033000033300c
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0080cf10c00b300230cc400f130c30c031330c4c0f1
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03830c2cc308300eccc08f302cf008fc020cc0800c2
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc3c33cf0cc003f0c0cf3033cf038330e000cc0c33
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 25159365397
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3000fcf0020c0383033300c400f1000c0c00c0c0333002
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 903365397
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333038033c0cc0f1c3c700c00c000cc0c4c02
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 1031373397
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c403f1300c40ccc3333000f1003330cf03003300f0000c30030033c0c0cc
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf3333cc0cf3cce0c0cc0333cc33b300e0c33b300230034c30d0c0383cce
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 1031381397
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x53206907d03c5cc81a41f40f000177d065d3080f88001a40f122a06907d03c00000641f405000127d0655280000000000c0000007d024300005300006405000057d065d30
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x122a06907cf4114c81a41f3d0522a01907cf4114c80641f3d0573201907cf410053107d0809603e200018f41000000003140400004090c50100001065d485603e200068f41
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1425929143553) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x177d064c563e23c000069a8000500000c0e00015f4093038f88f00001a1a0173107d0819400127d064a750000106555d2400004197525d0122907d08194530500000602
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x3203c06907e2c014c41f419830173107d0660ca80f01a41f8b0000107d0240c000500641f333203c019089f8a80f01a4227e3203c069089f8048a41f41983
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184782384538238) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408058014977857) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x6907c641f00069f41941f40069000641f409000180000), (unpackWindows 13 3 6 0x203e25cc80532048a80001700048c80f2a03c05cc00530048a000140000), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1425929143553) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184782384538238) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408058014977857) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1031413397
noncomputable def c380tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33030c30ccccc00cf0300333c3000cc33030000c030300f0c03330
noncomputable def c380tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4c00d303c40cf1333c4cc3130cc4cccc303300ccc300c400f1
noncomputable def c380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c380tll c380tlr
noncomputable def c380trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03b300eccc0b30c2cf308cccdcc008c0cd30c3400cd033373c02
noncomputable def c380trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf33330f0cf3c3300ccc3cce0c0cf330ecf038330e0c33b3033
noncomputable def c380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c380trl c380trr
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c380t⟩
theorem c380tll_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tll.values = true := by
  decide +kernel
theorem c380tlr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tlr.values = true := by
  decide +kernel
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c380tll c380tlr (by decide +kernel) c380tll_closed c380tlr_closed
theorem c380trl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trl.values = true := by
  decide +kernel
theorem c380trr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trr.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c380trl c380trr (by decide +kernel) c380trl_closed c380trr_closed
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1031429397
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0d00fc4c00d30cc4c031330c400f130c30c00c330300cf0000c000f00003000cc
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330c0cc3c330f3383c0e0c3380033cf30b3302cc3083c020c00b3002cf008300e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1031437397
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00d3303400f1330c4c33100fc4c30c00330c00c000c00cf033030c031
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc03330c3383cce0c0cf3cc20c03b3302cc00b3c02cc3083c0e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 1031469397
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03d330f400f1330c4c33100fc4c30c00330c00c000c00cf033030c031
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc03330c3383cce0c0cf3cc20c03b3302cc00b3c02cc3083c0e
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1031477397
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03d30cf400f133f30c03100fc4c0cc03330c00c000c00cf000330c3cc
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f3cffcf30f30cccc3f33cf3cc3033cc0cc30cecc008300e0f3380333
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1031493397
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4c03d003c400cc300c403f10ffc033f003fc00cf0000c030f00f3c0c00c
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc03330cf3830ce0f3383fcecc0080ffd33ff403fd303f4ccfd30ff4300e
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1031509397
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc3d00fc4c03d30cc4c031330c400f130c30cc0c00c300cf0000c000f03003000cc
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333030cc3c330f3383c0e0c3383033cf30b30c20f30b3302cc00b3c020c308300e
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1031517397
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf400f100fc4c03d0033003cc000c00cf030030c031
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf300ccc0f330c3cc3ccecc008300e0c3383033
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 1095373397
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c703100c000cc0300f1
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330ccc0e3337ccd300bc0e
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1095381397
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0370f133c7cf100c703100c000cc0300f1
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc333008c0ec334ccdf337c0e
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 1095389397
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f133c7cf100c703100c000cc0300f1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33c038c0ef334c02003bc0e
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 1095413397
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf1cccc0c00c000c003300ccc0c031
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cc330eccc383033cc008300e303340ccd33337300e
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 1095421397
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4cc3100cc4c33100c30c30c000c0c00c33030c031
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc3c0e0c0cc0c330c30b30c2cc00b3c02ccc08300e
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1095429397
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3130cc4cc0c000c00c3030030c30c
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c330c0383c0e0c0cf3302cc00b3c0200c0b30c2
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1095437397
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334ccf100334c0cd003c4c0f1000c0c00c300c40cf1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf303300ccc33330cc3b330ecc008300ecc0383033
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 1095469397
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4cf1f3c703100c000cc0300f1
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330ccc0e33f7cfd300bc0e
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1095493397
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff130030c031003c40ff0000c003f00cfc03ff0
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330c03833ce0ff38cffd303f4c3fd03ff73002
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1095501397
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40fdc3f7ff1cfc4ff1c0f7cf1c3c4cf1c0c4030003300c03c43f1
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33ff3bcce3f38033f038c023038ffd0ff73fdfff4cce
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1095509397
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c40f0c33c30c03133030030c000c00f3030030c30c
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300f4cc3d003f40cf133cc400f1303c4c3f1
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03833c2ccf08300e0c30b30c2cf00b3302cfc0803c2
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c33cc0cc0c330f0cf30cecf038330e0fc383033
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 1095517397
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd003f4c0fd30ff400f1000c0c00c300c40ff1
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcc3fcecc008300e0cf383033
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 1159373397
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033cc008300e0033800f1000c0c00c300c4000d
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 1159381397
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3140400006600c50129b98001c38d0a4a400070e3421b98001c38d0014a0000050101290001c38d0000539981f280005ce6607ca0014a00018e140000000000c0000003998030000040e660548084a400070e34
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x120063a48d40848070e9234014a70e65b8100040e66021f4040870e65b8101729c3996e04a6e600070d390000198155d04a4a400070d3901290000634e484a400070d3921b98001c34e400006607d05d
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1711788053) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1021b01c3a66614a6c070e999805ca70e6604a01021c3998128014a70e6604a0005ce6602958000018e8d2164a43400007068000500000a0e5ca48070e923452850000060200014e6602838000070e6604a
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x529b01c3a39b5ca6c070e8e6d729201c3999340848070e664c529201c399934086c070e8e6db98d00001c7200014018e8cac05ca70e8d26e01021c3a349b8014a70e8d26e4a434000071c8001201c39993
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407485051807334) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90787048301709) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0xe66000071c39901c38018e000180000), (unpackWindows 19 3 6 0xa6e621b98a4a42129004a45ca6c529b4086c00175ca4852924084800120004005ca005280408000140000), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1711788053) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407485051807334) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90787048301709) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1159389397
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf30020c03800ce003c4000d000c0c00c300c40002
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 1159397397
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb854a0513e000664c01500000a040000003281015065c2ae0b741970ab8000000006000540006614000065c2ae2f741970ab8
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xba1c0333596f7400cb9c1001c0333594a8700ccd65bdeeb856e8405400cb9c1000ab856e8405bae15ba12deeb856e84b7400cb9c1
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1184874105241) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16e65c1158b74199974ebdd06665d3800299704562a26001b8bae898006e2e9f260000c08002800040e00006665c58054199974e
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e8980cccf303b400196cd0ed00065b32a2603333cee8700cb86abdee65c115800700cb86a2a1c032e1a800280ccca3
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789092697174) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225595138) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19700198032c0030000), (unpackWindows 14 3 5 0x113e5ef72dee02dee899513ba1c54380075ee82dd002a00028000), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1184874105241) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789092697174) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225595138) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1159413397
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033cc008300e0033800f1000c0c00c300c4000d
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1159421397
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xdc003400f1303c40cf1300300031000c0033000030c031
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0ccc0ce000cc3033cc038330ecc00800c20c03800ce
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 1159429397
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf30020c03800ce003c4000d000c0c00c300c40002
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1159437397
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33130c30c031330c4cc0c000c0033030030030c
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf00b0c0dcc00b000d303c40cf1000340c0d
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc383c0ecf038300e0030830c2cc30b300e
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cc0c330f0cc3033303380033300cf3033
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 1159469397
noncomputable def c408tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x14a0000050114a49860e51f052927583947c00048018e51f0a5e07586103429781475840d052921983947c29780661840d0000051d6901429780019840d0000051d183000000000000c000000409183000052800064050a5e061861034
noncomputable def c408tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14a49d6107dd452850000060214a4866107dd4a5e075838d510004801907dd4529261841f7529780660e3544a5e051d68d4129780018e3544014a69025719000009183140400007460c50100528e51d5c64a5e061838d51
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c408tll c408tlr
noncomputable def c408trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xa49f00660e425e035475860e8049f00018e425e035861860e9780d0066183a5e034661860e9780d7586183a00014e51d68a800001907521614a5dd6908098000540918a0e00000e51d1808000500000a0e0001547462839780d0001983a
noncomputable def c408trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14a5d8610760c529775841d83005298394752c000500641d2b000006394752c529719841d8314a5d839481d9780d3947586a14a5c639481d8a49f51d60e422927d86183908a49f75860e4200529841d4978000075a40903
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 181003234971202) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1761756674) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 6 0xe51d51d69475875861861819860019860e50639475a41d61061840661000641d60e61838660e00639a40951d190246000180000), (unpackWindows 7 3 6 0xa5e014a5c529200048014a000140000), c408t⟩
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tll.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlr.values = true := by
  decide +kernel
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trl.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trr.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 181003234971202) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1761756674) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 1159477397
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033cc008300e0033800f1000c0c00c300c4003d
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 1159493397
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4003d300c400f100fc40ff00ffc030f0000c000f00cfc0c00c
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3830330033830ce0cf38cffdcc008c3fd303f403fd03ff4300e
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 1159501397
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033cc008300e0033800f1000c0c00c300c4003d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1159509397
noncomputable def c412tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c33133c30c30c03c30c031330300f30300303330000c00330cccc0030c
noncomputable def c412tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f4ccfd30cf70c3d330f4cf3d300f4003dc00f4ccf1303c40cf130fc40c3d
noncomputable def c412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c412tll c412tlr
noncomputable def c412trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03b300e0cf0b3cc200f0b33c2cc308c0c20c30b3f02cf00b3302003083cc2
noncomputable def c412trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cf3c33cc0cf3cce0c0cc0c333033b3f0e0033b330ecf038330e0fc3b30ce
noncomputable def c412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c412trl c412trr
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c412t⟩
theorem c412tll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tll.values = true := by
  decide +kernel
theorem c412tlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlr.values = true := by
  decide +kernel
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c412tll c412tlr (by decide +kernel) c412tll_closed c412tlr_closed
theorem c412trl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trl.values = true := by
  decide +kernel
theorem c412trr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trr.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c412trl c412trr (by decide +kernel) c412trl_closed c412trr_closed
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1159517397
noncomputable def c413tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03130c300f0c33c30c00c000c0033003cc0cc0c
noncomputable def c413tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003d30fc4cff1000f4c0f130cc4cf31003c40cf1
noncomputable def c413tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c413tlll c413tllr
noncomputable def c413tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd303f403fdc0ff400fd030f70c3d330f700fd
noncomputable def c413tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30b3f020030b3c02c3ff4cffdcc00b3302
noncomputable def c413tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c413tlrl c413tlrr
noncomputable def c413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c413tll c413tlr
noncomputable def c413trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0e0c03b300e0f0383fc20cf0b33c203f0b3fc2
noncomputable def c413trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f38c3ceccf3b30ce0fc3800ce3033803ce
noncomputable def c413trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c413trll c413trlr
noncomputable def c413trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3cf0cc00f3303cc0c33cff383033cc0cc3c33
noncomputable def c413trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcccff30ffcf33f300fccc3f30cfcc0ff3
noncomputable def c413trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c413trrl c413trrr
noncomputable def c413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c413trl c413trr
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c413t⟩
theorem c413tlll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlll.values = true := by
  decide +kernel
theorem c413tllr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tllr.values = true := by
  decide +kernel
theorem c413tll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c413tlll c413tllr (by decide +kernel) c413tlll_closed c413tllr_closed
theorem c413tlrl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlrl.values = true := by
  decide +kernel
theorem c413tlrr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlrr.values = true := by
  decide +kernel
theorem c413tlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c413tlrl c413tlrr (by decide +kernel) c413tlrl_closed c413tlrr_closed
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c413tll c413tlr (by decide +kernel) c413tll_closed c413tlr_closed
theorem c413trll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trll.values = true := by
  decide +kernel
theorem c413trlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trlr.values = true := by
  decide +kernel
theorem c413trl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c413trll c413trlr (by decide +kernel) c413trll_closed c413trlr_closed
theorem c413trrl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trrl.values = true := by
  decide +kernel
theorem c413trrr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trrr.values = true := by
  decide +kernel
theorem c413trr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c413trrl c413trrr (by decide +kernel) c413trrl_closed c413trrr_closed
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c413trl c413trr (by decide +kernel) c413trl_closed c413trr_closed
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 5063365397
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c03f303fcc30330c0380033003cf3002003c43002000c4003000030c00c300c4000e
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 10183365397
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00b3c0200cc4c331003c4c30c300c4cc0c000c0c00c00c30cc31
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30033c3c33003cc03f30f03830330c30b30c20c0380c33
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0ccc00), (unpackWindows 3 3 2 0x3300), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 11463365397
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3130cc4cc0c000c00c3030030c30c
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0f03830330f0cf30c2cf0080302ccc08300e
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 17863365397
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc300e0c0cc00f1000c0c00c300c73002
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 23047397437
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c0cd003c4c0f1033c73330300f00330000c330300ccc0c031
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff033f0cc3b330ec00fcccc20c038c0c23333730020330b300e
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 71437437
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f133c40f1c3c7cf1c0f30f000f0c3000c303003c3031
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0cc03f00f3033338c0ef03b0cdc0340cd300bcce
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 135437437
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03303b0cd3008303c3c703103c403c00c0c30c0f00cd
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 199437437
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd033340cf1003c4c0f1333c73330300f00330000c330300ccc0c031
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f33030cc3b330e00c0cccc20c038c0c2cc00800c20330b300e
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 391437437
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c03f30cfcc330f0cf0c03330000c33030030c33330
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33133cf0c031330c4cc3ccffc0c03c030f0c33c
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330233f373002cf008cccd003c4c0cd03334c3cd
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030f03803030cc0f3fc2cc30b3cc2ccf08300e
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 455437437
noncomputable def c423tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c333f00fcc33f30cc3c33c300ccc33030000c030300f0c33330
noncomputable def c423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc4cf31300c40c31330c4c33c33cf00c3c000f0c03c330f00031
noncomputable def c423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c423tll c423tlr
noncomputable def c423trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf00833020c00b30020f008cccd30f34c0cd0303400cd03334cfcd
noncomputable def c423trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c3f030f038000300c0f33c2cff0b30c20fc0b3f02cf308300e
noncomputable def c423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c423trl c423trr
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c423t⟩
theorem c423tll_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tll.values = true := by
  decide +kernel
theorem c423tlr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tlr.values = true := by
  decide +kernel
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c423tll c423tlr (by decide +kernel) c423tll_closed c423tlr_closed
theorem c423trl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trl.values = true := by
  decide +kernel
theorem c423trr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trr.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c423trl c423trr (by decide +kernel) c423trl_closed c423trr_closed
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 519437437
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc03ff00f3c33cf00cfc33f300c3c33c30000c33030cccc330f0
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc4cf31330c4033130cc40f3c33cf0033c300f0cc3c30cf0c031
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0830c20300b3c02ccc080fcd33f3403cd30334cccd30f373002
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c3f03030383c0e0cc0c3fc2cff0833c20f30b3cc2ccf08300e
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 775437437
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703c00c0c3000f3031
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfc0ec334c023038333
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 1095437437
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd303c40cf1333c4c031000c33030300f000f1
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333ccc3803330cccf300e3333730020c038330e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
