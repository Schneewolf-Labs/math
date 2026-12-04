import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c425M : Machine 4 := unpackMachine4 3493497217
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c30c007301
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc33f0cf0f2c33403203c803e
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
noncomputable def c426M : Machine 4 := unpackMachine4 3685497217
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c03e30cc0f2c334032c3cb0c13c040c10c0403030c3001cc040cd
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 3813497217
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f0103070c1c00430100c0c300007301
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033f0f2c33403203c803e
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 3941497217
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c30430100c303030c3301
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03e300f0f2c33703203c803e
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 4005497217
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c30c007301
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e300c0f2c334032c0cb0f2
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 4069497217
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00f8c0303cb0cdc0cb0f2c304f01030430100c0c30cc040cd
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 4133497217
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30730100c0c300c04f01
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300c03ec0c80f2c3c8003
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 4325497217
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1c004c0100c0c300004301
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0f200f8c0300cb032c0340cdc3340f2
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 4389497217
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03e300f0f2c0c80f200f80cd03070c1cc0403030c03013c070cd
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 4453497217
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033730100c0c300c04f01
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03c03ec0c80f2c3c8c03
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 4645497217
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f01fc0430100c0c30f007301
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e30cc0f203370cdc0cb0f2
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 4709497217
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdfc040c1c30730100c0c300c04f01
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc33f0cf0f2c0cbc3203c803e
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 4773497217
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307f01030730100c0c300c04f01
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc33f0cf0f2c33703203c803e
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 4965497217
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00f8c3303cb0cdc0cb0f2c304f01030430100c0c30cc040cd
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 5093497217
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30730100c0c300c04f01
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033c03ec0c80f2c3c8c33
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 5221497217
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc0fc3cb0cd03c803ec304f01030430100c0c30cc040cd
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 5285497217
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f01030700100c0c300004301
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300f0f2c33403203c803e
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 5349497217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30730100c0c300c04f01
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300f0f200cb03203c803e
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 5541497217
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c803ec00c0c100c0c300c040cd
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 5861497217
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc0fc3cb0cd03c803ec304f01030430100c0c30cc040cd
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 5925497217
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc07c0100c0c303004301
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00fb03330cc0f203370cdc0cb0f2
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 5989497217
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdfc040c1c30730100c0c300c04f01
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f033f0cf0f230cbc3203c803e
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 6245497217
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03ec0cf0f2c3340f200f8cc103070c1cc0403030c03013c040cd
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 6309497217
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff3c803ec0cc0cd03c830100c0c300304cf2
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 7717497237
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03340f200f830100c0c3000300c1
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 7717497337
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03340f200f830100c0c3000300c1
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 7717497437
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03340f200f830100c0c3000f00c1
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 7717497537
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc33f03fc3cf0c3c0cf00fc3fc0cf00fc0f3000c0c3003c003c
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c0fe0ff8f0f00f80f20fc80cd03043c10f3433e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 7717497557
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03340f200f830100c0c3000f00c1
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 7717497577
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03340f200f830100c0c3000f00c1
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 9061497217
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cc04f0103070013004c3000c30300004301
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303f0f200fb03e00cb032c0340cdc3340f2
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 9125497217
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1c004c0100c0c300004301
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0f200f8c0300cb032c0340cdc3340f2
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 9189497217
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1c004c0100c0c300004301
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0f200f8c0300cb032c0340cdc3340f2
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 9765497217
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304301cc04f01c004c0100c0c300007c01
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c0f2c3c803ec334032003700d0337032
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 9829497217
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ccc0f00fbc3203c8c3303340c1003400100c0c300c04032
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 10277497217
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f200f80c100c0c300c040cd
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 11621497217
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e000c00f03040cd00c0c300c040f2
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 11685497217
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334f0103070c1c00430100c0c300007301
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03003f00f00f800300c80f2c3cb003
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 11749497217
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0c103370cdcc04f0100c0c300c040c1
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300c00fc03c00303cb0f200fb003
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 11941497217
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e000c00f03040cd00c0c300c040f2
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 12261497217
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e00cc00f03040cd00c0c300c040f2
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 12325497217
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10334f01fc040c1f00430100c0c303007301
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f303cc33f0cc00f00f8033c0c80f2c3cb033
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 12389497217
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03303c803ef0cc0cd30c830100c0c300307c32
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 12645497217
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e00cc00f03040cd00c0c300c040f2
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 12709497217
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e00cc00f03040cd00c0c300c040f2
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 14245497217
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc01cc0040c01c3004c001000c030303c0c03001
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3700c130034c301cf0040301c0c0400c1
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30332c00c8c03200cc830cd30c3400cdc033730cd
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc30c3cc30c3003003cb00f2000fb3003
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 14309497217
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d30c37330100c043301003040c010f0073030000c030303c0c33c01
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0fc30c3000f8c03ecc30cc332003cb30cd3033430cd00cc8c0f2
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 14373497217
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d30c37330100c043301003040c010f0073030000c030303c0c33c01
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0ff30c3000f830c3300fcc332003cb30cd3033430cd00cc8c0f2
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 14565497217
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c303f003c830cd00cc8003e00c34030100304f030000c030300300400cd
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 14885497217
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30dcc034f00df003400c100034300d3f004f00103004f030000c03030000040301
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3cc303fcc0cc003e0c0cc30f3f0ccbc03200ccb30cd0033430cd000c800f2
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 14949497217
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1548520d40004a9052900003b414a5af68003b257b5e000e4740a68003b2500010a414a4002000391d0000000c8040000072511535200006000000000180010e0000601af380001807b5200006014d7800391d
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa68ed0a3d029b2a428f5af6ca90a3d029b0a428f54d780768357b5e01da0d5af6c290a3d7b5e39520d40050e54835535e39520d54d7da148357b5f48520d40055a148357b5f68520d40050076835
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432323442741) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x535e01d9b09ed78e546c2001401d9b080050e546c2535f6851b09ed7da146c2535e3951b09ed7d2146c200154851b094d7d2146c2535e0000e380a68072a3d6bda01ca8f4002000038e7b5e0000e380055a146c2
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1af680037db6bda01c9f4c0a680037db6bda3b41f4daf6ca907d3029a3b41f4c0a680727d36bdb0a41f4daf6800048f029b0a41f4ded780036ca0014000db294d780036ca029a000123c0a6ca907d3
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119432627906) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852891269693) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b0e54b42948500390ed095210a400018000), (unpackWindows 7 3 5 0xf6bd4d7b5ed029a00280020000), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432323442741) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119432627906) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852891269693) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 15013497217
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x154a520d40005a9052900003b414a5ef78003b25535e000ec95af78003b2500014a414a4002000391d0000000c80400000725116bd200006000000000180010e00006014d480001807bd200006000a68003b25
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa68076a3d6bde3b528f5ef78ed4a3d029a3b528f5af7da94a3d7bdf6a528f54d78ed4a3d029b6a528f5af7d294a3d7bdf4a528f40a6d294a3d00143b520d40050076835535f4a528f54d7da94a3d
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1437157429) c476tll c476tlr
noncomputable def c476trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bdf4a51f4d4d7d2947d36bdf4a51f4def7800048f535e000123daf7800048f029b4a51f4c00500036ca00143b51b0800500766c200154a51b09af78076a3d7bde01da8f4002000038e00156a51b080a6800048f
noncomputable def c476trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef780037db535e000df6daf780037db7bde01d9f4d4d780767d36bde01d9f4c0a680037db7bde3b51f4d4d78ed47d36bde3b51f4def7da947d3535f6a51f4daf7da947d3029a3b51f4c0a680767d3
noncomputable def c476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44789483475) c476trl c476trr
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432237861437) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3b0ed4b5294a500018000), (unpackWindows 7 3 5 0xf7bdaf7a9af029a00280020000), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1437157429) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476trl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476trl.values = true := by
  decide +kernel
theorem c476trr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476trr.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44789483475) c476trl c476trr (by decide +kernel) c476trl_closed c476trr_closed
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432237861437) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 15461497217
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f01fc040c1f00430100c303030c3301
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03ec0f8c03c0c80f2f3040cdc3370f2
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 15525497217
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc07c0100c0c30c004301
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3c803e300f03203370cd00c80f2
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 15589497217
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f01fc0430100c0c30f007301
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e300c0f203370cdc0cb0f2
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 15653497217
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c30f007301
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f000f003300f0f2c33703203c803e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 15845497217
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304301cc04f01c004c0100c0c300007c01
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc0f2c3c803ec334032003700d0337032
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 15909497217
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c30f007301
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff03e300f0f2c33703203c803e
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 15973497217
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f01fc040c1f00430100c0c303007301
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300c03fc0ff0f2c33703203c803e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 16165497217
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f01fc0430100c0c30f007301
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e30cc0f203370cdc0cb0f2
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 16229497217
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c30f007301
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f8c33f0cc0f2c337032f0cb0f2
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 16293497217
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c30f007301
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cf0f2c33703203c803e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 16485497217
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f01fc0430100c0c30f007301
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e30cc0f203370cdc0cb0f2
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 16613497217
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10037f01cc04f010304c01f00400100c0c30c004301
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00f8c3330ff03203cb0cd30340cd00cb0f2
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 16741497217
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307f0103070c10c0730100c303030c0f01
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00fb03ef00c0f203370cdf0cb0f2
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 16805497217
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c30c007301
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f8c03f00c0f2c334032f0cb0f2
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 16869497217
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdfc040c1c30730100c0c300c04f01
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc03f00f0f2c0cbc3203c803e
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 16933497217
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdfc040c1c30730100c0c300c04f01
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff003f00c03ef0c80f2c3c8003
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 17125497217
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc03f00c0f200cbc3200fbc0d0034c0d0c0403030c000103040cd
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 17189497217
noncomputable def c494tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22dbd378dc803af4de37200ebe394dc88b6e0de37200eb8378dc88b6f4e537200ebd394dc80000000060004580001808b6e00036822dbe394dc8
noncomputable def c494tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe88378e358b634de38d62d8e394e3503a38e538d62d88378e350008000f0b62d8d394e3503af8de37200000003201000001e1c440e8d394e35
noncomputable def c494tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2395488095688) c494tlll c494tllr
noncomputable def c494tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b16ef1ca45745bbc72915b16f29ca45745bca72914007729ca4500018e51ce400053787398b638de38d40e8e378e3500014e51ce40006378739
noncomputable def c494tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x745a0000e09d16ef1bc5d001dbc6f175b168000382745bca6f174007729bc5d6c5a006f175d16801bc5d6c5bca6f175b16ef1bc5d
noncomputable def c494tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1995557445) c494tlrl c494tlrr
noncomputable def c494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62498770485) c494tll c494tlr
noncomputable def c494trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d16f29c8d2001dca72349d16ef12bc6001dbc4af19b16f29c8d2745bca4af180077292bc66c5a0022e79d168008b9e6c5bca4af19b16ef12bc6
noncomputable def c494trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d16ef1b8e2001dbc6e389d16f29b8e2001dca6e389b16ef1b8e26c5a006e389d16801b8e2745bbc723480076f1c8d2001c000e389b16f29b8e2
noncomputable def c494trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861582178514) c494trll c494trlr
noncomputable def c494trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe8d3786ef8b638de1bbe2d883786ef03a20de1bbe2d8d3786ef03a34e51bbe2d8e3946ef03a20001a3e2d880006ef8b634e51bbc0e8e3946ef
noncomputable def c494trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3a38de25ce2d8d37897303a34de25ce2d8e37897303a38e525ce2d883789738b634e525cc0e8d3949738b638e525cc0e88378973
noncomputable def c494trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62515545839) c494trrl c494trrr
noncomputable def c494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2393236308995) c494trl c494trr
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872334) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xde39ca7378df29b00378de29bc0378c7294e500018000), (unpackWindows 7 3 5 0x7462d8800e745ad8b40020000), c494t⟩
theorem c494tlll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlll.values = true := by
  decide +kernel
theorem c494tllr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tllr.values = true := by
  decide +kernel
theorem c494tll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2395488095688) c494tlll c494tllr (by decide +kernel) c494tlll_closed c494tllr_closed
theorem c494tlrl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlrl.values = true := by
  decide +kernel
theorem c494tlrr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlrr.values = true := by
  decide +kernel
theorem c494tlr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1995557445) c494tlrl c494tlrr (by decide +kernel) c494tlrl_closed c494tlrr_closed
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62498770485) c494tll c494tlr (by decide +kernel) c494tll_closed c494tlr_closed
theorem c494trll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trll.values = true := by
  decide +kernel
theorem c494trlr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trlr.values = true := by
  decide +kernel
theorem c494trl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861582178514) c494trll c494trlr (by decide +kernel) c494trll_closed c494trlr_closed
theorem c494trrl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trrl.values = true := by
  decide +kernel
theorem c494trrr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trrr.values = true := by
  decide +kernel
theorem c494trr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62515545839) c494trrl c494trrr (by decide +kernel) c494trrl_closed c494trrr_closed
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2393236308995) c494trl c494trr (by decide +kernel) c494trl_closed c494trr_closed
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872334) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 17253497217
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0f200fbc0303040cd00c0c300c07c32
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 17445497217
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c30f007301
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f8c33f0cc0f2c337032f0cb0f2
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 17509497217
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f200fbc3303040cd00c0c300c07c32
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 17573497217
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f200fbc3303040cd00c0c300c07c32
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 17765497217
noncomputable def c499tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe88134d357472002687731c8009a1d0008000ecb400000767110000000060004580001800000000c805d168009a1d
noncomputable def c499tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1daa4e915d1cce93a45cc733a4e91731ca693a4500014d51ce40072693a4574729a4e9140074e93a45
noncomputable def c499tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86460217) c499tlll c499tllr
noncomputable def c499tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d1cea9aa4574733a6a91731cce9aa45001daa6a91731ca69aa45cc73aa4e914007269aa4574729a6a9140074e9aa45
noncomputable def c499tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcc720000e0a398d354d65745a0000e0a398d274d6503a204d35963988134d6503a349d35940e8d354d65
noncomputable def c499tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3512455506501) c499tlrl c499tlrr
noncomputable def c499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2000626989637) c499tll c499tlr
noncomputable def c499trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76a938d2001d3a4e349d1cce938d2cc733a4e349d1ca6938d27472002634b31c80098d2001c9a4e34b31ca6938d2
noncomputable def c499trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1daa6a349d1cce9a8d2cc733a6a34b31ca69a8d2cc73aa4e348007269a8d274729a6a3480074e9a8d2
noncomputable def c499trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2000626989266) c499trll c499trlr
noncomputable def c499trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe8d274ccf8e62000329c0e88134ccf8e6204d333e3938000483cc73aa6a34800700038da8b4e000120c0e8800068f
noncomputable def c499trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8e634d527ae398d2749eb03a34d527ae39881349eb03a34d5333e398d354ccf03a204d27ac0e8d2749eb
noncomputable def c499trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446204554447) c499trrl c499trrr
noncomputable def c499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2000627017938) c499trl c499trr
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872334) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xd5353a6934d5354a4e804d3549ce934d2600240018000), (unpackWindows 8 3 5 0xcc72e8e639881d1001ce8b40020000), c499t⟩
theorem c499tlll_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tlll.values = true := by
  decide +kernel
theorem c499tllr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tllr.values = true := by
  decide +kernel
theorem c499tll_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86460217) c499tlll c499tllr (by decide +kernel) c499tlll_closed c499tllr_closed
theorem c499tlrl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tlrl.values = true := by
  decide +kernel
theorem c499tlrr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tlrr.values = true := by
  decide +kernel
theorem c499tlr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3512455506501) c499tlrl c499tlrr (by decide +kernel) c499tlrl_closed c499tlrr_closed
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2000626989637) c499tll c499tlr (by decide +kernel) c499tll_closed c499tlr_closed
theorem c499trll_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trll.values = true := by
  decide +kernel
theorem c499trlr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trlr.values = true := by
  decide +kernel
theorem c499trl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2000626989266) c499trll c499trlr (by decide +kernel) c499trll_closed c499trlr_closed
theorem c499trrl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trrl.values = true := by
  decide +kernel
theorem c499trrr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trrr.values = true := by
  decide +kernel
theorem c499trr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446204554447) c499trrl c499trrr (by decide +kernel) c499trrl_closed c499trrr_closed
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2000627017938) c499trl c499trr (by decide +kernel) c499trl_closed c499trr_closed
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872334) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 18021497217
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c303030c3301
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00fb03ef00c0f2f3040cdc3370f2
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 18085497217
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c30c007301
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc03f00f0f2c33403203c803e
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 18149497217
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307f01030730100c0c300c04f01
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc03f00f0f2c33703203c803e
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 18725497217
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c30f007301
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cf0f2c33703203c803e
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 18789497217
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f200fbc3303040cd00c0c300c07c32
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 20517497237
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0cd03c803e033030100c0c3000300c1
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 20517497277
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03340f200f830100c0c3003300c1
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 20517497337
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040cc0f303013cc0cf000c0c300cc0ff0
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc03e0f340f20fc833e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 20517497357
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03340f200f830100c0c3003300c1
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 20517497497
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03340f200f830100c0c3003f00c1
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 20517497537
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff030130f00fc00c0c300fc0cfc
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0ff8c3f33fc03e03340f20fc80fe
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 20517497557
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8c3f03340f200f83010304c3c00c0c3003f03c1
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 20517497577
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc03e03c83f230fc30103040fc00c0c300ff00cd
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 21797497217
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f200f80c100c0c300c040cd
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 23077497237
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0c00c303030c0301
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc0f80fec3fb0f203370cd03c803e
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 23077497337
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe30fc0cd03c803e303030100c0c3000300c1
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 23077497377
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f200f80fe0c040c100c0c3030300cd
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 23077497397
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc0f200f80fe0c040c100c0c3030300cd
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 23077497537
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff030130f00fc00c0c300fc0cfc
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0ff8c3f33fc03e03340f20fc80fe
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 23077497557
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f200f80fe0c040c100c0c3030f00cd
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 23077497577
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f200f80fe0c040c100c0c3030f00cd
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 23077497597
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20c040c10334cfc00c0c3030f0ffc
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f00f80fe0ff80ff
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 24485497217
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e0f0cc3f03040cd00c0c300c040f2
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 24741497217
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3430103040cd3cc0cf000c0c300cc0ff0
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0f0cc3f0fc803e0cf8f3f
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 25125497217
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00d00c34300d00037c00dcc0340c0100c040001000c030303c00400c1
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc00ffcc0cc30f300fcc00f2000fbc0320c334003200cc83033
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 25509497217
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f330fccff0fc80cd03c830100c0c30030403e
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 1317817297
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0304c0c130c040301c0c0400c10c33303f030fc03030000c3003000fc330cc
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff8c00f00ff8003ec00fb03fe003c800cdc03343fc1c3f04cfc1cff0700f2
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 7717817297
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff8c00f0033400f2000f803010030403f0000c030300c3300fc1
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 8997817297
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3300ff00ffc003f0000c030300c3c033f0
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f043f010030433010ff30300100c040f01
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c528tll c528tlr
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc0cf30f3c0ffe000f803fe3003c0ff200fc8c3f2003c803cd03f34c032303c8cff2
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 14117817297
noncomputable def c529tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10e000e510f248003944000001c5ae0f24c5b16a84c9316c5aa000045b16b84c9201c5aa004380716a83c9201c5aa0f2480001800000000060004380001804c920000600043c5b16a8
noncomputable def c529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x838b6874002362da1d000116d1c44000362d201000001d1c440020003a1d0000000c804f24b62d9444c92d8b65113248e2d944010e38b6510f248e2d944010ed8b65100000e2d201
noncomputable def c529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1315467966788) c529tll c529tlr
noncomputable def c529trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x801c4ed800245b13b64c9316d9524043c5b65493c9316d9524002000038e3c9201d9526499362db25010e01d95264990e2db259264000ec948790e2db2521e4d8b6c953248076549
noncomputable def c529trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x21e516c52de49945b14b721e401c52dc879000048f9264000123e49900714b721d4d8b63688750e2d8da925438b636887500038da001c38b6348007362d8d29254000e36a495362d8da
noncomputable def c529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879062738) c529trl c529trr
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 582236519205) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22d880716c5a38b40018000), (unpackWindows 7 3 5 0x124c887926493c92021c0020000), c529t⟩
theorem c529tll_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tll.values = true := by
  decide +kernel
theorem c529tlr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tlr.values = true := by
  decide +kernel
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1315467966788) c529tll c529tlr (by decide +kernel) c529tll_closed c529tlr_closed
theorem c529trl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trl.values = true := by
  decide +kernel
theorem c529trr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trr.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879062738) c529trl c529trr (by decide +kernel) c529trl_closed c529trr_closed
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 582236519205) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 15397817297
noncomputable def c530tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x39bc80534580002010000000c804044be6fa4c0112000e93004480efa4c011369be93000000737c00112fb4dec0044dad37b0011277cdec0000000018001120000601345800779001120b4dec00004df37c0
noncomputable def c530tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1345be6fb4d22696b5b4b534580efb4d22680b5b4b489a1df6d2d226937db4b489a3ed6d2d226803bf4b40023e6fc25000969bf0953458000b1d000001e20440004df88110008000f09489a0016d2d
noncomputable def c530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65466881) c530tll c530tlr
noncomputable def c530trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x20000e7880021df34be000937cd2f8002000048e01136b699468b20000382000801cd2f804482da6514d176b5ad340449dfa6514d160b5ad353458016b4d4d1677dad35345cdf6b4d4d16fb5ad34044beda651
noncomputable def c530trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x89a5ad35bf22680b4d6fc89a3ed35bf226877cd6fc89a000058f2268001d6fc89a4df35bf2258fb5a7a88964df69ea22580b5a7a889600169ea002169be78889600ef9ea225877da7a88965ad69ea
noncomputable def c530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2212952546) c530trl c530trr
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324421151565) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x2d6b3ed605ad37d8efb0016b5a6fb4c169cdf33be601ced37be6f01de001c0018000), (unpackWindows 5 3 5 0x11344d1602240020000), c530t⟩
theorem c530tll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tll.values = true := by
  decide +kernel
theorem c530tlr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlr.values = true := by
  decide +kernel
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65466881) c530tll c530tlr (by decide +kernel) c530tll_closed c530tlr_closed
theorem c530trl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trl.values = true := by
  decide +kernel
theorem c530trr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trr.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2212952546) c530trl c530trr (by decide +kernel) c530trl_closed c530trr_closed
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324421151565) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 16677817297
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0400c1c03070301cc330030130c04c0cc0033300ccc0fc000300c0c003f030fc030cc
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300fc003fc00ff03fe000f803fe30ff800f20c0cb303200334cfc10ff073fc1c033700f2
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 20517817297
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf01003043fcc0c33033cc00c0433f003fc030f0000c0303000fc03ff0
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03f00ff80ffe303fc03f203fc80fcd0033403cd003c8003e
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 21797817297
noncomputable def c533tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45b16b8010e01c5ae0eab80716b8baae01c5ae2eab80001800000000060004380001803aae000060000000716b8
noncomputable def c533tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaae38b65100438e2d9443aae38b6510eab80039443aaf16c5ae2eabc5b16b8010e000e512eab8003944
noncomputable def c533tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18192471736) c533tlll c533tllr
noncomputable def c533tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20e2da1d000001d1c4400045b47110008000e8740000e2d2013aaed8b6512eabb62d9440000000c804000362d201
noncomputable def c533tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3aae0025526eabc5b4729010e0025524043c5b4729010e01d1ca4eab8074729baae01d1ca4eabc5b4729
noncomputable def c533tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 593680925) c533tlrl c533tlrr
noncomputable def c533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18176203076) c533tll c533tlr
noncomputable def c533trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8750e2da5dbaaed8a55248750003a5d55d4000e974043b629549010e38a5524eab8e29549baae38a5524eabb629549
noncomputable def c533trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21d516c6e988750071ba655d401c6e988750000ba621d4d8b6975575362da5d00080000e395750000ba6
noncomputable def c533trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474530826845) c533trll c533trlr
noncomputable def c533trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55dc38b63480070e2d8d221dc38b634887700038d2000801c4ed800245b13b6001c000e34957700038d2
noncomputable def c533trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55e516c52dd57900714b721e516c52dd579000048f21dcd8b6349577362d8d221e4000123c87900714b7
noncomputable def c533trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1935857874) c533trrl c533trrr
noncomputable def c533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474589039526) c533trl c533trr
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207132648777) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22d880716c5a38b40018000), (unpackWindows 7 3 5 0x1755ceabaaea21d4021c0020000), c533t⟩
theorem c533tlll_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tlll.values = true := by
  decide +kernel
theorem c533tllr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tllr.values = true := by
  decide +kernel
theorem c533tll_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18192471736) c533tlll c533tllr (by decide +kernel) c533tlll_closed c533tllr_closed
theorem c533tlrl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tlrl.values = true := by
  decide +kernel
theorem c533tlrr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tlrr.values = true := by
  decide +kernel
theorem c533tlr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 593680925) c533tlrl c533tlrr (by decide +kernel) c533tlrl_closed c533tlrr_closed
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18176203076) c533tll c533tlr (by decide +kernel) c533tll_closed c533tlr_closed
theorem c533trll_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trll.values = true := by
  decide +kernel
theorem c533trlr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trlr.values = true := by
  decide +kernel
theorem c533trl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474530826845) c533trll c533trlr (by decide +kernel) c533trll_closed c533trlr_closed
theorem c533trrl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trrl.values = true := by
  decide +kernel
theorem c533trrr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trrr.values = true := by
  decide +kernel
theorem c533trr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1935857874) c533trrl c533trrr (by decide +kernel) c533trrl_closed c533trrr_closed
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474589039526) c533trl c533trr (by decide +kernel) c533trl_closed c533trr_closed
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207132648777) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 23077817297
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33400f2003043fcc00c040fc10cf3030cc00f3003f0000c0303003fc00fcc
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffc00ff303fcc3ff03ff8003e00ff80ff200fc833f20ffc8c03f
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 16677817497
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0fc03fe3c0fc00f200337f032000f800c1fc3f003010c3f000300c0c003f03c3f00fc1
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 20517817497
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff8f03f0033400f2000f803010030403f0000c030300c3f00fc1
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 101977297
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13c040c1c30430100c0c303033301
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f80fec3f80f23f040cdc3370f2
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 165977297
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04f0103070c1000430100c0c303033301
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03e03fb0fe00c80f23f040cdc3370f2
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 229977297
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c10c0730100c0c303030f01
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f80fec3f80f203370cd00cb0f2
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 293977297
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c10c0730100c0c303030f01
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303fb0fe000f0f203370cd03c803e
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 421977297
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00c0cd03c803e0c040c100c0c3030303c1
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 485977297
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04f0103070c1300430100c0c303033301
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec00c03ec0f80fec0c80f23f040cdc3370f2
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 549977297
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb00330c80f200f80c10f04c0c00c0c300c040cd
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 741977297
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13c040c1c30430100c0c303033301
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303300f80fec3f80f23f040cdc3370f2
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
