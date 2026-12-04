import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c429M : Machine 4 := unpackMachine4 718891357
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0c103370cd000700100c0c3000300c1
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 718891377
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80c100c0c3000330c1
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f038f32f0c8332cccbf32
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 718891397
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0e00cccf23ccbf32f3c833203370cd030403030c000cc307332
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 718891437
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3cbc0efccb3323cc8cf2c3370c1033403c00c0c300304332
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 718891457
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c3040cdc334c0100c0c3000f00c1
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c03bc0e00cfcf23ccbf3233c800e
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 718891477
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cdc3340c100c0c3000f30c1
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2f03bf320ccb3323cc8cf2
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 718891497
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd00f303c00c0c30f0c00c1
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f3cbc0ec0cff320ccb3323cc8cf2
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 718891557
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3cbc0efccb3323cc8cf2c3370c1033403c00c0c300304332
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 718891577
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203370cd0cc80c100c0c3000f30c1
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf2fcc80f2c3cbcf2
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 718899217
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc33403203070c100c0c30000400d
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f038f32f0c8332cccbf32
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 718907217
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0e00cfcf2fcc8cf2003b332c334332c30403030c00c10334f32
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1998915217
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03b03333c8f32fccbcf20cc80cdc3340c100c0c30c307332
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 3278915217
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0cd00cb03203070c100c0c3000040cd
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cbc0ec0cff320ccb3323cc8cf2
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 4558915217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c33403230cb0c100c0c3003040cd
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ec0cccf2ccc8f32fccbcf2
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 5838915217
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cfcf2fcc8cf2f03b332c334332c30403030c00c10334f32
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 9678915217
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334032c0040c100c0c3000070c1
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf2f03b0333ccbf32f0c8332ccc8cf2
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 10958915217
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c334032c0cb0c100c0c3003040cd
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cbc0ec0cff320ccb3323cc8cf2
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 12238915217
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cfcf2fcc8cf2f03b332c334332c30403030c00c10334f32
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 14798915217
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03b03333c8f32fccbcf20cc80cdc3340c100c0c30c307332
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 16078915217
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203370cd0cc80c100c0c3030070c1
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff038033c0cc00efcc8cf2f3cb00e
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 17358915217
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0cd30cb0c100c0c3003040cd
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ec0cccf2ccc8f32fccbcf2
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 18638915217
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc0ccc3300ffcf23ccbf3233cbc0e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 22478915217
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03b03333c8f32fccbcf20cc80cdc3340c100c0c30c307332
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 23758915217
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c334332cccb0c100c0c3003040cd
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ec0cfcf203cb0f233c8c0e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 718931257
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc30c0010cc33330c3cc33300c00c30f330000c33030fccc3c30c
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f337fccdf03343ccdcf3370cc133307c0c1c0304c0c103307ccc1
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c8f0f23cccbf3320c3cbc3320cccbf032cc0c8f03200ccb3332
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f3f33ccf30efcc3bc033ff3c8f00e0f3cb3cf23f3cbf00e
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 718931277
noncomputable def c454tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3300c0303330cccc0f330c0cc0c330000c3303000cc3c330
noncomputable def c454tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0304f30cfcc3000c1f0c30330c00c33030c30c33330c
noncomputable def c454tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c454tlll c454tllr
noncomputable def c454tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccdc3337fcc130337c0cd0f3073cc1c3304ccc1f3304fcc1
noncomputable def c454tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccb30323c0cbf0323f337fccdf33343ccdcf334c032
noncomputable def c454tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c454tlrl c454tlrr
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c454tll c454tlr
noncomputable def c454trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f20c3c800f2c03c8c0f2cccc8f33230ccbc3320cccbf332
noncomputable def c454trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c83cf2cf3c8fcf2c33c8ccf23c3cbf0f2033cbccf2
noncomputable def c454trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c454trll c454trlr
noncomputable def c454trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc3bc30e0cc3b330e00c3b030ecc038f00efc038c30e
noncomputable def c454trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc0cf3c33ccccf3c03ccc0f3300cfc033003cfc0f3
noncomputable def c454trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c454trrl c454trrr
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c454t⟩
theorem c454tlll_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlll.values = true := by
  decide +kernel
theorem c454tllr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tllr.values = true := by
  decide +kernel
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c454tlll c454tllr (by decide +kernel) c454tlll_closed c454tllr_closed
theorem c454tlrl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlrl.values = true := by
  decide +kernel
theorem c454tlrr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlrr.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c454tlrl c454tlrr (by decide +kernel) c454tlrl_closed c454tlrr_closed
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trll_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trll.values = true := by
  decide +kernel
theorem c454trlr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trlr.values = true := by
  decide +kernel
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c454trll c454trlr (by decide +kernel) c454trll_closed c454trlr_closed
theorem c454trrl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trrl.values = true := by
  decide +kernel
theorem c454trrr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trrr.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c454trrl c454trrr (by decide +kernel) c454trrl_closed c454trrr_closed
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 718931297
noncomputable def c455tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330f0cc03330cccc30330000c3303000cc0c330
noncomputable def c455tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30cf0c30330cccc33030c0c033300c00c30c30c
noncomputable def c455tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c455tlll c455tllr
noncomputable def c455tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc1f33043cc1cf3070cc10030700c103304ccc1
noncomputable def c455tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf337cccd0f3370ccd30337c0cd03334cccd
noncomputable def c455tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261313) c455tlrl c455tlrr
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c455tll c455tlr
noncomputable def c455trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3320cccb33323ccc8c332ff3340332c0ccbc332
noncomputable def c455trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c038fcf2ff3c83cf2cc3c8f0f2fc3cb3cf2
noncomputable def c455trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c455trll c455trlr
noncomputable def c455trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033ccc38f30efcc3bc30e00c3b030e30c38330e
noncomputable def c455trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cf0cf3333cfc0f3003cf00f3303cc0cf3
noncomputable def c455trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c455trrl c455trrr
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c455t⟩
theorem c455tlll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlll.values = true := by
  decide +kernel
theorem c455tllr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tllr.values = true := by
  decide +kernel
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c455tlll c455tllr (by decide +kernel) c455tlll_closed c455tllr_closed
theorem c455tlrl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlrl.values = true := by
  decide +kernel
theorem c455tlrr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlrr.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261313) c455tlrl c455tlrr (by decide +kernel) c455tlrl_closed c455tlrr_closed
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trll.values = true := by
  decide +kernel
theorem c455trlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trlr.values = true := by
  decide +kernel
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c455trll c455trlr (by decide +kernel) c455trll_closed c455trlr_closed
theorem c455trrl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trrl.values = true := by
  decide +kernel
theorem c455trrr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trrr.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c455trrl c455trrr (by decide +kernel) c455trrl_closed c455trrr_closed
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 718931337
noncomputable def c456tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c33cf03ccc33f303fcc33c303f0c0f030000c33030030c33330
noncomputable def c456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0ccc333c30cccc33cf0cf30333c0ccffc3c00ccc030030c
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c456tll c456tlr
noncomputable def c456trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c83cf2f0f37cfcd00cc830cdf333400c1ccf333fccf03343ccd
noncomputable def c456trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f3f3fcfcf33f03cfccf3f00cfcc333f038f30e3fc3bc333
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c456t⟩
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tll.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tlr.values = true := by
  decide +kernel
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trl.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trr.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 718931357
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e7eeeb11271aeb1ac44ac6bac6b112acb800053c9c6a07fbac2b1a81feeb001e7ac6b11271a815eeb0ab2e0001ea0079807eeb00001ac6b07000000001809b120000602acb800050c0001eeeb072b1a815eeb0
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8d62ff77556358abddd553ce2ff77556358f758d558d638d63554f38f758d553ce2af775540038fddd4d000f8d63534003f758d4d0001dd60806b1afbbac440000000c80400063582013cd8000fc94f38e358d55
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687302872132) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3ce3dd62ba8f38e358aea8d638d62baa71afbba8e2ac6bac6a388079fbba8e2ac6beeea388079eb1a8e2000f8d62648003f75899201e6000183a356000ff5d00000190e080006b04382000e000e64a71aeb1a8e2
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8d58003efee3560003bfb8d58002afeeb1a81fe676ac6a05799da71a81fe6763cd8000120eb1a807e6768d62ff76baa71a807e6768d62af76ba8f388fddaea8d623f76ba8f38abddaea3ce2ff76baa71a815e676
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429063367402) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428267179869) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0xff015e00fcff755ee8fddf775ac6bbac6358001e00280018000), (unpackWindows 9 3 5 0x56359c6a03ce3589e718d5879b00038000), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687302872132) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429063367402) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428267179869) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
