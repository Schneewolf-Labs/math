import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part018
noncomputable def c433M : Machine 4 := unpackMachine4 21420641267
noncomputable def c433tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f30cfccccf30c3cc0cf300fcc00f3000ccc033303c00000003c030f0303cc
noncomputable def c433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f23c0c800320c0cbf0320fc070f0133c070001cff30000103c073f01
noncomputable def c433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c433tll c433tlr
noncomputable def c433trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f3c0ffb30fe00ff8c3fe303f800fec03fb303e000f8303e3c0f830fe
noncomputable def c433trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333ff3cffcf0ff0c3ff30ff0cffc303f003fc3ff3c3fcccff3cffcf00ff
noncomputable def c433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c433trl c433trr
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c433t⟩
theorem c433tll_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tll.values = true := by
  decide +kernel
theorem c433tlr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tlr.values = true := by
  decide +kernel
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c433tll c433tlr (by decide +kernel) c433tll_closed c433tlr_closed
theorem c433trl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trl.values = true := by
  decide +kernel
theorem c433trr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trr.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c433trl c433trr (by decide +kernel) c433trl_closed c433trr_closed
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 21379041387
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20ccc3320c0403203c83cc3f300cc00000c03330001
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfcff333cc3f330fcf3f
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 21420641467
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffcfef0f8cfe03cfc3200040323ff000003f03fcfff0c3e
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 21391841547
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83010f0403203f03fc00000c00f00001
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fcc03f03383ce03ccc3f
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 21423841547
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe03cc3c100000fc0004032
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 22662313207
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f20cc80f23f34ccd0f3403203040010c040c000003000f000cd
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fc3f33fcc0f30c3833333cfc3f
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 22694313207
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc803ef3340cd333403200340010304f000000c00330030d
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcf330fc33f03ccf33fccfc3300ccc330ccccf3
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1094241247
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf300c80ce000400000303c1
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 1094241287
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e033803303043c1000000c0004032
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 1094273427
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f300c800e03380c10f0403c0000c00000400d
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 1094305427
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3003403203380010000c0000f03c1
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 1094313427
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f300c800e03380c10f0403c0000c00000400d
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 1094385427
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0400fc00004003c0000030003c000303c
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc03ce003cc00f2000f4303d000c800ce
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 1094393427
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f403203380010000c0000f03c1
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 1094305447
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300cb03cd000c833c1c0f04c3c100f34300100007000103cf00000000f3003cc3cf003c1
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf3c33ccccf30c3cc00f3c03cc0cf3c3338c0ce0333800cec3cc8cf32c0338ccce
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 1094345447
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc130043c1cf04001000003cc0f3001
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333380f3c3cc0cecff4032c0cb0ce
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 1094385447
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30043c130f43fc000003c03f0001
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f380f333cc3f23ff4032c0c80ce
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 2374241467
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80ce03cc3c1000003c0004032
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 4934241467
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e03380f30f04032000003c0004c32
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 6214241467
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03300380ce03cc3c100c8001000003c0304c32
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 8774241467
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803320300403c1000c8033c03cf00f00000000300000f00001
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c00f3033cc00cf0ffc800ce0c3c83cf20cfc80cce
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 11334241467
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc800320c0c8033203cf0000100000003c00cf003c1
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c0cf30033c03cf003380cce0f3c833f20ffc800f3
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 15174241467
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03cfc3203380ff00c80010f04c3c000003cf0f0c32
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 22854241467
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80ce03cc3c1000003c0004032
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 24134241467
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3e8b8adf128fa00eb7c40124b8adf124fa2e2b7c401240001e9004900eb7c4000000004024fa000079ca3e80001e724fa00eb7c4
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x249f15c68b9f478007a2e249e75c68b9f479d71a2e7d1e0000e08002000048a000004b48040002e2d201249e0000e089278007a2e
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x25a4df4780eb8d2249eb8ae349f47ae2b8d2000803ae3280022e2b8ca000800264d80021d71936000915c64d892780eb8d2
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3e915c56fe8fa1d715bf012515c56fe4fa45715bfa3e8001d6fc0491d715bf000115c5a4c04900075bf93e8001d6fe4fa1d715bf
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30873235) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149569731118) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x115c4eb8ae2b01d600240038000), (unpackWindows 7 3 5 0x147d24fa00927d1e493c0020000), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30873235) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149569731118) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 1094249487
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c80ce30cc3c1000003c00040cd
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 1094257487
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320338c330f0400d000003c00040cd
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1094265487
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e0338c330f040cd000003c0004032
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 1094289487
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf340fcd0300403c100334033c03cf00f00000000300000f00001
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc30f3033cc3cf303338303300cc80f320033800f3
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 1094305487
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc800cd00f340fcd03cf0000100000003c00cf003c1
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc0cf30f3cc33f30c0cc00f303cc800ce0333830f3
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 1094329487
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f3033bcfd00c8c3303f40010f04c3c000003cf0f0cfd
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 1094337487
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf0043c1000003c0004c3d
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cc0f333cf0323ff7ffd00c80ce
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 1094345487
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0f073c13f04001c00403c0003000c0f0c01
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cccce30cc0f330380cecff4032c0cb0ce
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 1094377487
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c80ce30cc3c1000003c00040fd
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 1097449207
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf300c80ce0f04000000400d
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1097473207
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e03380330f0400d00000010304032
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 1097529207
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203383c10000c00000403d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 8777545207
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c10c073010304001c00730000003003c00c01
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c320ff73fd00cb33d03f703d3f0403d0cf70fd
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b0ce303830e3c383f23fc80f2ccc8f3233c800e
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcfcc0cfc33f0f333ccfce0f3b3ce03cc3f3
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 21577545207
noncomputable def c471tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04301cc04f013f0000100003c0cf03001
noncomputable def c471tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83fdcff4032ccf40fd00f703d0cf70fd
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c471tll c471tlr
noncomputable def c471trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf380cec338ccecfc8ff2c3c8cf20fc8c0e
noncomputable def c471trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fcf3f33f380f3c3ccff3
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c471t⟩
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tll.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tlr.values = true := by
  decide +kernel
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471trl.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471trr.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 15177553207
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f43c10003c00000403d
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc0f330fcc33f3f4032033bc33
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 2383841207
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03380f30f040000004032
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 3663841207
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03380f30f040000004032
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 15183849207
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000400d
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 15183857207
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000400d
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 15183865207
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000400d
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 15183873207
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f00380ce00cc3c100340010000c000304032
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 15183889207
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000400d
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 15183897207
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000400d
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 15183905207
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000400d
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 15183913207
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f00380ce00cc3c100340010000c000304032
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 15183929207
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000403d
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 15183937207
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f403df0f4cfd3007c010000c0000043c1
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03cccf3f3cf0323ff7ffd00c80ce
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 15183953207
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00f4c3df0f40010000c00f0003c1
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cc03f30fcc33f3f4032033bc33
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 15183977207
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f00380ce00cc3c100f40010000c000304032
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 15183993207
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000403d
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 16463889207
noncomputable def c488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c01c0004300103004cf00000000f00c3c000001
noncomputable def c488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03200f3703cd000c8c3c10f00403c1c0f0433c1
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52225) c488tll c488tlr
noncomputable def c488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30333b0cce3333b00cec3cc8cf3200338c0ce
noncomputable def c488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3f000ff003f03cfcccf30c3cc0cf3c33cc3cf3
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c488t⟩
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tll.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlr.values = true := by
  decide +kernel
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52225) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trl.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trr.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 19023889207
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc80f3200f340fcd000c80c0100f040f000000003000000400cd
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc33f30ffcc003f0c3cc0cf3033383033003cc3cf3
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1126305227
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c100f3400010c0043f0133f00300c00000c00030f003f0c
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf30ffcc0cfe003cc30f330fc8cff2000c8c03203cc800fe
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1126313227
noncomputable def c491tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc03c000c0c30030000030003003300
noncomputable def c491tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc3300ccf00fc00030c0c
noncomputable def c491tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 960) c491tlll c491tllr
noncomputable def c491tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c0073ccc330ccc0f30fcc
noncomputable def c491tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cc04f010304cc1
noncomputable def c491tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c491tlrl c491tlrr
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c491tll c491tlr
noncomputable def c491trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83cdcf340cdc03430dcc370cd
noncomputable def c491trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb3f200fb0f20ccb33203c83f2
noncomputable def c491trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c491trll c491trlr
noncomputable def c491trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cc3feccf80fec3fb3fe
noncomputable def c491trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0f3ccccf3303cccf3
noncomputable def c491trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c491trrl c491trrr
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c491t⟩
theorem c491tlll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlll.values = true := by
  decide +kernel
theorem c491tllr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tllr.values = true := by
  decide +kernel
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 960) c491tlll c491tllr (by decide +kernel) c491tlll_closed c491tllr_closed
theorem c491tlrl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlrl.values = true := by
  decide +kernel
theorem c491tlrr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlrr.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c491tlrl c491tlrr (by decide +kernel) c491tlrl_closed c491tlrr_closed
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trll.values = true := by
  decide +kernel
theorem c491trlr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trlr.values = true := by
  decide +kernel
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c491trll c491trlr (by decide +kernel) c491trll_closed c491trlr_closed
theorem c491trrl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trrl.values = true := by
  decide +kernel
theorem c491trrr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trrr.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c491trrl c491trrr (by decide +kernel) c491trrl_closed c491trrr_closed
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1126345227
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3007c010f07c0c00030003030001
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f3f80f333cc0fefff4032c0c8cfe
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1126385227
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x56d5b02637a3c26e9200009c44a495b00000a240009b02637a3c26d5b02637a3c92b7400000100dd25800000a240000000000100a4b140000010001374000001000009b00000a24
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x26d5b8dded55156d5b8dded5510009b00002551a495b000025510009b8dded551000008dde72010000000131201013740013195cdab740013195c0000000002201dd25800002551
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1528948227873860) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x26e92026377aa56e92026377aa92b6a0000048a0000002637792000044c6efd9e000040000048aa4b0a0000048a56e92001315610000400131beddd24a00131bed0136a0000048a
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xdab744c6ef6cb0009b000098aba495b000098ab013744c6ef6cb000004c6ef3830000000009893dab6a4c6efdb60000400009dc6dd24a00009dc6dd258000098ab
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21347269803446) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 684523298952545) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x2637001314c6ef0000900000), (unpackWindows 14 4 5 0x56d5b26d5ba495b0009bdd258dab740137456e9226e92dab6a0136add24a0000400000), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 3) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 3) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 3) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1528948227873860) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 3) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 3) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 3) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21347269803446) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 3) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 684523298952545) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1126393227
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1c004c013f303cccf30001c330c0c033000c0003000c030ccc
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3c3cf3fe03cccf3c3fb03203fb3fd3f043fd00c83fe
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1126241247
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f300c80fec3f83c1cf040010000c0cc004fc1
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1126305267
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03200f340fcd000c8000100000300c0fc3003c1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc30f3033cc0cfe30fc8cff2003f800f3
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 1126313267
noncomputable def c497tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0040c13330fcc0004fc03030f000000c003300f0c
noncomputable def c497tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f3430dcc340cd3f0400d33043c1cf0700d
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c497tll c497tlr
noncomputable def c497trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0fec0f833eccfb0f2cfc833200cb032ccc803e
noncomputable def c497trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccf3303cf0f330cc333cff8033c0cf333
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c497t⟩
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tll.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tlr.values = true := by
  decide +kernel
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497trl.values = true := by
  decide +kernel
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497trr.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 1126345267
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f333cccfec0c80fef3fbffd0ff4ffd00040003033c0c0f04032
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 1126393267
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d0ff4fc10f073c100f4fcc0004c0c0000c003333001
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf303cf0f30fcf0fe0ffb03e00cb03203fb3fe
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 1126249287
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040010000c003033001
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc0fec034032c0fb0fe
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 1126257287
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040010000c003033001
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc0fec034032c0fb0fe
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 1126265287
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040010000c003033001
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc0fec034032c0fb0fe
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 1126273287
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f070c133043c100070010000c0030300c1
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3c0f80fec03403200fb0fe
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 1126289287
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cc00f3300f8c00d000c800fe00f0400010c30730000000030000c030000d
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 1126313287
noncomputable def c505tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13c30001c004cc00000c003c00c0c
noncomputable def c505tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3700d0c34fc133043c1cf0400d
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c505tll c505tlr
noncomputable def c505trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f833eccf803ec3340320ccb03e
noncomputable def c505trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccf3303cc33300cf03330cf333
noncomputable def c505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c505trl c505trr
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c505t⟩
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tll.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tlr.values = true := by
  decide +kernel
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505trl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505trl.values = true := by
  decide +kernel
theorem c505trr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505trr.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c505trl c505trr (by decide +kernel) c505trl_closed c505trr_closed
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 1126329287
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040010000c003033001
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc0fec0f4032c0fb0fe
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 1126337287
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f403dc0f4fc10f073c1ff04cc13007c0100040003000c0cc007cc1
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3c0cc0fec3f80f3c0cbffd00cb3fdf3f43fd3ff703e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 1126377287
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c100070010000c0030300c1
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0fec0cc0f300fb03e00f703d00c80fe
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 1126241327
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f8001000000c30303c1
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 2406241387
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03cc3c10000c0c0004032
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 3686241387
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03cc3c10000c0c0004032
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 4966241387
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03cc3c10000c0c0004032
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 8806241387
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03cc3c10000c0c0004032
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 10086241387
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03cc3c10000c0c0004032
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 11366241387
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03cc3c10000c0c0004032
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 21606241387
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f300010c04f0c00000c03030ccc
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f300fc0fe0cc80f20fc83fe
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 24166241387
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3f300fc3fe03c80fe03cc03200043c133300003030f0c3f30332
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 25446241387
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fe03cc3c10000c0c0004032
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 1126305427
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f80f3303403200f80010f07c000000c0030f000d
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 1126385427
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f403203f80010003c0030f03c1
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 1126305447
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x276eb8ca9840021e32c6d013b15c59740000171201013a03c59749db9e32a610000000880404ec658bbc276e000080404d80f19300000000040004e8000bac013715c64c000061e9201
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x276e78ae34c9dbae2b8d3276e001e24c0022e2cdf600012c3d20c000000b893ede915c5728002000bec6ede803c57280004658792edc80000e08002000058a00092c3fa980021e2cdf6
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 585313389) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x119617191e328ae203c6587ae2b3c56002c0038000), (unpackWindows 4 3 5 0x13a4edc0020000), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 585313389) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 1126345447
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43c10ff40010000c3cf0f3c01
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cccfe00cb03203fbcfe
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 1126385447
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffdf0f7c010f07cfdfff3cfc3ff3c3c0000c3c33f0001
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf30fcc0f33ffbffe33cccfef3f83f200cb03203f83fe
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 2406241467
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c0043c1cf04c3c000003cc0f0001
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc3cc0cfc33f0fe30cbc3203f80f3
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 8806241467
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf320c3c800320300403c13c0c80f3c0fcf0303c000000f0000cf00001
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c3fcf033cc30cf00f3c00fe033f83ff20cfc8f3f23ffc800f3
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 15206241467
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3203f80f300043c10000c3cf0f0032
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 21606241467
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0f333fccfef0c80fef3f83c1fff00010ff000030f3c3c3ff0032
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 25446241467
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6eb8aeb12f5b80ebac40126b8aeb1275bae2bac401260001e9004980ebac40000000040275b800079cbd6e0001e7275b80ebac4
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24eb15c6ebab7a8007bae24ea75c6ebab7a9d71baeadde0000e08002000048a000004b48040002e2d20124de0000e0893a8007bae
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x803ae33c04980075bf9d6e001d6fef5b80075bf00000025a4c0001d71693000800266d80021d719b6000915c66d80004571693
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadeab8ae37c93a80eb8dfadea03ae37c93aae2b8df012715c575e75bc5715d7012675c575e75b9d715d7bd6e75c575ef5bc5715d7
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 585283791) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987893660590) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x115c4eb8ae2b01d600240038000), (unpackWindows 7 3 5 0x17ade75bd6f524ea024c0020000), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 585283791) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987893660590) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 1126249487
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c0043c1cf04c3c000003cc0f0001
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303cc0fec334ccd00cb0fe
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 1126257487
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0cc0f303f8ccd00cb0fe3f043c1cf040010000c3cc00700d
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 1126265487
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0f073c13f040010000c0030f3001
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303cc0fe3334032c0fb0fe
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 1126289487
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd0ff3430cd0300403c100f340f3c0fcf0303c000000f0000cf00001
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffccfff30f3cc33f33cfcc00f30c3cc0cfe03cc800fe3c0cc0cf3
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 1126297487
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf343fcd00c340f0d0c334000103004333c00000303c0fcf003c1
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccf0f3033ccfcf3033f8f03300cc80f32003f800f3
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 1126305487
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3430cd0f334030d0000403c103c34333c0c0f03c3c0cf0000000c3003cc00ff003f3c
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff33f3ccf3f3003ccf3333fcccf0f33c0cc00fe033f8033e000c80c3203cf8fc33
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 1126329487
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3303cfcfd00c80fe00043c10000c3cf0f0cfd
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 1126337487
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c010000c3c00043c1
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cc0fefff4032c0cbc33
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 1126241527
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x43fc3ff00fc00003c030f0cfc
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe03cc3f20f0403203c80fe
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 1126241567
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf300c80fe000400030f03c1
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 2406241587
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c80fe03cc001000003c30f03c1
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 8806241587
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c0320cc80fe3cf0001000030030f03c1
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 10086241587
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f3033c3fe0fc80fe03cc0320c043c13ff000030f0cfc00040f2
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 11366241587
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33203f80f300043c10000c3c3cf0032
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 15206241587
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe03cc3c10000c3c0004032
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 21606241587
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040010c04cfc00003c030f0ffc
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc3fe03c83f203f80f3
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 22886241587
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe03cc3c10000c3c0004032
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 24166241587
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc0fe0ff83f300c80010f04cfc0000c3c3ff03f2
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 25446241587
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f303f83fe0fcc0010f04cfc0000c3c3ff0032
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 1129449367
noncomputable def c548tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330cfc000330ccc000000c00030300c3c0
noncomputable def c548tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3403c10c034330103f3000010c0043f01
noncomputable def c548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c548tll c548tlr
noncomputable def c548trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c80f32303c8c03200f340fcd000c80332
noncomputable def c548trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc0cf30cfcc00f333fc800fe033f830f3
noncomputable def c548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c548trl c548trr
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c548t⟩
theorem c548tll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tll.values = true := by
  decide +kernel
theorem c548tlr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlr.values = true := by
  decide +kernel
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c548tll c548tlr (by decide +kernel) c548tll_closed c548tlr_closed
theorem c548trl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trl.values = true := by
  decide +kernel
theorem c548trr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trr.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c548trl c548trr (by decide +kernel) c548trl_closed c548trr_closed
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 1129449467
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc130373c1f0043c13f04001c0040fc0003000c3f0c01
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c3f80f3c3cf03230fbfcdcf34fcd00c80fe
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 1129489367
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f83c1000000c0004c0d
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 1129489387
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x7001c03030ccc333003c00c0000030000c0000c
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cd003700d30343c1cf070c13c040c13304fc1
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c551tll c551tlr
noncomputable def c551trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ecccb0f2cfc8032c0cb3cd33343cd3f34332
noncomputable def c551trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff330cc0f3c3cf3fe00cf0feccf80fe0ffb033
noncomputable def c551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c551trl c551trr
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551trl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trl.values = true := by
  decide +kernel
theorem c551trr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trr.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c551trl c551trr (by decide +kernel) c551trl_closed c551trr_closed
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 1129489567
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fe03cc0f200c833203f8ccd3034f0d000400000f033c0f04fcd
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 1129489587
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f83c1000003c0004c0d
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 1129505207
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32300c83f0d00f340fcd0fc0403c10000000010c004300d
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc00f30c3cc0cf3030f800fe30fc8cff2000f80cfe
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 8809513207
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03ccc0d00000010f04032
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 21609513207
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3034f0d333430100000c000043c1
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f300fc0fe0cc80f20fc83fe
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 1129529207
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f83c10003c000004c3d
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 15209553207
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f0fc0fef3f4032f0ccc3df0f40010003c000f04cfd
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 1129569367
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320cc80fe0f04c3d00000cc0004f3d
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 1129569387
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc004c01cf330cc0f300013f003c0cf030c000000c033000cc
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fdccf4c3d0cf4f3dcf04cc10f040c1cc04f01c304fc1
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f833ecfcb0f20fc803ecccb0320cc8ffd0ff73fd00c80f2
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf303cf0f30fcc333cccc3fe03fb0fecff8f33
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 1129569567
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f303f80320fc83fe33f43c130f43fc00000fc0004ffd
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 1129569587
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0fe3ff40320ff83c130f43fc00000fc0004cfd
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 1129585207
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf300c80fe0f040000004c3d
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 8809593207
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c0320cc80fe0f04c3d00003000004f3d
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 21609593207
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f430100003c000043c1
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc3fe03c83f203f80f3
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 2412641227
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cf0f303fbc3230fb0fe3f043c1cf04001000300cc004032
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 2412641247
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cf0f303fbc3230fb0fe3f043c1cf04001000300cc004032
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 2412641267
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cf0f303fbc3230fb0fe3f043c1cf04001000300cc004032
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 2412641287
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100cb0c10f073c10007001000000cc0300c1
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cf333c0f3c3cc0cf03fb0fef0c803e30f8033
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 2412641367
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0fef0c8c3e03cc3c100cb00c000000c0004c32
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 2412641567
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff20fc8ff233c8032f0cbcf200043fccff00fc000303cc3f03c1
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c3f3333c3cffff83fe3ff8cfef0f80fef3f80f3
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 3692649207
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cf0f303fbc3230fb0fec0373c13f0700100000010f04032
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 3692689207
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccccff0c8c3e03f800dc0340010000c000f04032
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 3692729207
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73c13f070010000c0000043c1
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f3c3cc0fe00cbc3230fb0fe
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 8812641247
noncomputable def c575tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35471fb6a64001c7eda9909471fb6a64751c7eda99354d00f6a4c0000000040094d00f6a4c753403da93000200f6a64
noncomputable def c575tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12964c5ce40005931711000164c5ce4000000220103a803d99a28ea00f6668a6a803d99a00000131201
noncomputable def c575tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19865233000) c575tlll c575tllr
noncomputable def c575tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d4d1ecc551751c7b315475471ecc55125347b315440071ecc551a3a964c5ce69aa593173900087b315449471ecc551
noncomputable def c575tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6a964c5da40ea5931769a3a964c5da68ea00fdd590128001f5669aa0007d5903a803f756404a5931769
noncomputable def c575tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3662834091345) c575tlrl c575tlrr
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62907422521) c575tll c575tlr
noncomputable def c575trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28ec80f69a6d534000267804c80009a603b203da69a9a9800099e26660000e0a9a980003820008000122894d000099e
noncomputable def c575trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd51c7b273189471ec9cc6751c7b273180020009cc6039403d92ca8e500f64b2a69403d92c80071ec9cc6
noncomputable def c575trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18523055282) c575trll c575trlr
noncomputable def c575trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25347b262add471ec98abd51c7b262ac0071ec98ab7534001e7d8000000989300087b262ac9471ec98ab
noncomputable def c575trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3b203f6d3f54d0007b4f03b203f6d3c94d0007b4fd5347b262ae9a98007b4f0132001ed3dd4d0007b4f
noncomputable def c575trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013566638251) c575trrl c575trrr
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2034069700314) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3657567306626) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7e80f63d9200240038000), (unpackWindows 17 3 5 0x6a9a75344a6a8ec81d901334d528ea01d401294d4f5473a8e251c00380020000), c575t⟩
theorem c575tlll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlll.values = true := by
  decide +kernel
theorem c575tllr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tllr.values = true := by
  decide +kernel
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19865233000) c575tlll c575tllr (by decide +kernel) c575tlll_closed c575tllr_closed
theorem c575tlrl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlrl.values = true := by
  decide +kernel
theorem c575tlrr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlrr.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3662834091345) c575tlrl c575tlrr (by decide +kernel) c575tlrl_closed c575tlrr_closed
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62907422521) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trll.values = true := by
  decide +kernel
theorem c575trlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trlr.values = true := by
  decide +kernel
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18523055282) c575trll c575trlr (by decide +kernel) c575trll_closed c575trlr_closed
theorem c575trrl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trrl.values = true := by
  decide +kernel
theorem c575trrr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trrr.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013566638251) c575trrl c575trrr (by decide +kernel) c575trrl_closed c575trrr_closed
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2034069700314) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3657567306626) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 8812641287
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc3e03f80f30f04032000030c0007c32
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 8812641327
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2fccbcf2f0c83c100c8332fc3030c3c30c0c000000cf030001
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffe03cfccf0ff8cfef3fbf3ef0f8f3e03f8ffe
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 8812641347
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c8fcf23c0c8033203cc80c0100f040f0c00000030c000040032
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c00f3033cc30cf0fcf800fe3ffc8303e0ccf80cfe
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 8812641367
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfbcf2ffc8f32f0c8332fcc803200043c13c300000c0030cfc30c32
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf033fffe03ccccf0ff8cfef3fbf3ef0f8f3e03f8ffe
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 8812641387
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f04f0cfc300013033c0c0000300003030c
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbcf23fcbff23ccbf3230cbc320cc8cf2
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff03c0cf03cc00f303cccf
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part018
