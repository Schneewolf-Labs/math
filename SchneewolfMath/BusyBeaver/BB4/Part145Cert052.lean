import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c4294M : Machine 4 := unpackMachine4 451188477
noncomputable def c4294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0cc40f10cf4c0c00c0cf03fc0f0c
noncomputable def c4294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c3f2ccc80f2c3cb3f2
noncomputable def c4294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4294tl c4294tr
noncomputable def c4294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4294t⟩
theorem c4294tl_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294tl.values = true := by
  decide +kernel
theorem c4294tr_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294tr.values = true := by
  decide +kernel
theorem c4294t_closed : every (GhostNGram.checkLocal c4294M c4294S 1) c4294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4294tl c4294tr (by decide +kernel) c4294tl_closed c4294tr_closed
noncomputable def c4294 : VerifiedNonhalting4 := ⟨c4294M,
  GhostNGram.check_neverHalts c4294M c4294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4294t_closed)⟩
noncomputable def c4295M : Machine 4 := unpackMachine4 451196477
noncomputable def c4295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c4c0c00c0cf03fc0f0c
noncomputable def c4295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0f3f2c0cb332c3c80c3
noncomputable def c4295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4295tl c4295tr
noncomputable def c4295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4295t⟩
theorem c4295tl_closed : every (GhostNGram.checkLocal c4295M c4295S 1) c4295tl.values = true := by
  decide +kernel
theorem c4295tr_closed : every (GhostNGram.checkLocal c4295M c4295S 1) c4295tr.values = true := by
  decide +kernel
theorem c4295t_closed : every (GhostNGram.checkLocal c4295M c4295S 1) c4295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4295tl c4295tr (by decide +kernel) c4295tl_closed c4295tr_closed
noncomputable def c4295 : VerifiedNonhalting4 := ⟨c4295M,
  GhostNGram.check_neverHalts c4295M c4295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4295t_closed)⟩
noncomputable def c4296M : Machine 4 := unpackMachine4 518244477
noncomputable def c4296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e330f00ecfc70320c380f1c3c4c0c00c00f033303f1
noncomputable def c4296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4296t⟩
theorem c4296t_closed : every (GhostNGram.checkLocal c4296M c4296S 1) c4296t.values = true := by
  decide +kernel
noncomputable def c4296 : VerifiedNonhalting4 := ⟨c4296M,
  GhostNGram.check_neverHalts c4296M c4296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4296t_closed)⟩
noncomputable def c4297M : Machine 4 := unpackMachine4 521444477
noncomputable def c4297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc38cc303c40303033032
noncomputable def c4297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4297t⟩
theorem c4297t_closed : every (GhostNGram.checkLocal c4297M c4297S 1) c4297t.values = true := by
  decide +kernel
noncomputable def c4297 : VerifiedNonhalting4 := ⟨c4297M,
  GhostNGram.check_neverHalts c4297M c4297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4297t_closed)⟩
noncomputable def c4298M : Machine 4 := unpackMachine4 524644477
noncomputable def c4298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0c30e0fcb3f2030c0f20ccb33203c40303030f0cc0cb0f2
noncomputable def c4298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4298t⟩
theorem c4298t_closed : every (GhostNGram.checkLocal c4298M c4298S 1) c4298t.values = true := by
  decide +kernel
noncomputable def c4298 : VerifiedNonhalting4 := ⟨c4298M,
  GhostNGram.check_neverHalts c4298M c4298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4298t_closed)⟩
noncomputable def c4299M : Machine 4 := unpackMachine4 527844477
noncomputable def c4299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3030f3f20c38cc3cccb0320cc8f0c00c0c0c03c70f2
noncomputable def c4299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4299t⟩
theorem c4299t_closed : every (GhostNGram.checkLocal c4299M c4299S 1) c4299t.values = true := by
  decide +kernel
noncomputable def c4299 : VerifiedNonhalting4 := ⟨c4299M,
  GhostNGram.check_neverHalts c4299M c4299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4299t_closed)⟩
noncomputable def c4300M : Machine 4 := unpackMachine4 534244477
noncomputable def c4300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0f2cfc830e03c703200c0c0c3c33332
noncomputable def c4300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4300t⟩
theorem c4300t_closed : every (GhostNGram.checkLocal c4300M c4300S 1) c4300t.values = true := by
  decide +kernel
noncomputable def c4300 : VerifiedNonhalting4 := ⟨c4300M,
  GhostNGram.check_neverHalts c4300M c4300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4300t_closed)⟩
noncomputable def c4301M : Machine 4 := unpackMachine4 537452477
noncomputable def c4301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd00c8f0c00c40f10030c0c00c0c303cc030c
noncomputable def c4301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0c30e030ccc3c3c83f20ccb33203cb3f2
noncomputable def c4301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4301tl c4301tr
noncomputable def c4301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4301t⟩
theorem c4301tl_closed : every (GhostNGram.checkLocal c4301M c4301S 1) c4301tl.values = true := by
  decide +kernel
theorem c4301tr_closed : every (GhostNGram.checkLocal c4301M c4301S 1) c4301tr.values = true := by
  decide +kernel
theorem c4301t_closed : every (GhostNGram.checkLocal c4301M c4301S 1) c4301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4301tl c4301tr (by decide +kernel) c4301tl_closed c4301tr_closed
noncomputable def c4301 : VerifiedNonhalting4 := ⟨c4301M,
  GhostNGram.check_neverHalts c4301M c4301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4301t_closed)⟩
noncomputable def c4302M : Machine 4 := unpackMachine4 537460477
noncomputable def c4302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c4302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4f3103c70f1c0c4c313330fcc00c4331
noncomputable def c4302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c4302tll c4302tlr
noncomputable def c4302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83cdcf34fcd03370cdc03430dcc34ccd
noncomputable def c4302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c33b3ce330c30ec3cb3f2c03b30e
noncomputable def c4302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4302trl c4302trr
noncomputable def c4302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c4302tl c4302tr
noncomputable def c4302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c4302t⟩
theorem c4302tll_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tll.values = true := by
  decide +kernel
theorem c4302tlr_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tlr.values = true := by
  decide +kernel
theorem c4302tl_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c4302tll c4302tlr (by decide +kernel) c4302tll_closed c4302tlr_closed
theorem c4302trl_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302trl.values = true := by
  decide +kernel
theorem c4302trr_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302trr.values = true := by
  decide +kernel
theorem c4302tr_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4302trl c4302trr (by decide +kernel) c4302trl_closed c4302trr_closed
theorem c4302t_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c4302tl c4302tr (by decide +kernel) c4302tl_closed c4302tr_closed
noncomputable def c4302 : VerifiedNonhalting4 := ⟨c4302M,
  GhostNGram.check_neverHalts c4302M c4302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4302t_closed)⟩
noncomputable def c4303M : Machine 4 := unpackMachine4 537468477
noncomputable def c4303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c30e330f3f2cccb0f200380cd00c40f1303003030c0f303c33032
noncomputable def c4303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4303t⟩
theorem c4303t_closed : every (GhostNGram.checkLocal c4303M c4303S 1) c4303t.values = true := by
  decide +kernel
noncomputable def c4303 : VerifiedNonhalting4 := ⟨c4303M,
  GhostNGram.check_neverHalts c4303M c4303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4303t_closed)⟩
noncomputable def c4304M : Machine 4 := unpackMachine4 537492477
noncomputable def c4304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c30e330f0f2c0cb332cfc80f13c300313cc003030c033030300cd
noncomputable def c4304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4304t⟩
theorem c4304t_closed : every (GhostNGram.checkLocal c4304M c4304S 1) c4304t.values = true := by
  decide +kernel
noncomputable def c4304 : VerifiedNonhalting4 := ⟨c4304M,
  GhostNGram.check_neverHalts c4304M c4304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4304t_closed)⟩
noncomputable def c4305M : Machine 4 := unpackMachine4 537500477
noncomputable def c4305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313030f0c00c4cf000c0c303cc0ff0
noncomputable def c4305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cfc830e330f33203343cdc0cb0f2
noncomputable def c4305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4305tl c4305tr
noncomputable def c4305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4305t⟩
theorem c4305tl_closed : every (GhostNGram.checkLocal c4305M c4305S 1) c4305tl.values = true := by
  decide +kernel
theorem c4305tr_closed : every (GhostNGram.checkLocal c4305M c4305S 1) c4305tr.values = true := by
  decide +kernel
theorem c4305t_closed : every (GhostNGram.checkLocal c4305M c4305S 1) c4305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4305tl c4305tr (by decide +kernel) c4305tl_closed c4305tr_closed
noncomputable def c4305 : VerifiedNonhalting4 := ⟨c4305M,
  GhostNGram.check_neverHalts c4305M c4305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4305t_closed)⟩
noncomputable def c4306M : Machine 4 := unpackMachine4 537508477
noncomputable def c4306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c4c0c00c0c303cc0f0c
noncomputable def c4306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f3f20ccb332c3c830e
noncomputable def c4306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4306tl c4306tr
noncomputable def c4306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4306t⟩
theorem c4306tl_closed : every (GhostNGram.checkLocal c4306M c4306S 1) c4306tl.values = true := by
  decide +kernel
theorem c4306tr_closed : every (GhostNGram.checkLocal c4306M c4306S 1) c4306tr.values = true := by
  decide +kernel
theorem c4306t_closed : every (GhostNGram.checkLocal c4306M c4306S 1) c4306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4306tl c4306tr (by decide +kernel) c4306tl_closed c4306tr_closed
noncomputable def c4306 : VerifiedNonhalting4 := ⟨c4306M,
  GhostNGram.check_neverHalts c4306M c4306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4306t_closed)⟩
noncomputable def c4307M : Machine 4 := unpackMachine4 537516477
noncomputable def c4307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c40f10334c0c00c0c303cc0f0c
noncomputable def c4307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30c0c0c3330f3f20ccb332c3c830e
noncomputable def c4307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4307tl c4307tr
noncomputable def c4307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4307t⟩
theorem c4307tl_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307tl.values = true := by
  decide +kernel
theorem c4307tr_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307tr.values = true := by
  decide +kernel
theorem c4307t_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4307tl c4307tr (by decide +kernel) c4307tl_closed c4307tr_closed
noncomputable def c4307 : VerifiedNonhalting4 := ⟨c4307M,
  GhostNGram.check_neverHalts c4307M c4307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4307t_closed)⟩
noncomputable def c4308M : Machine 4 := unpackMachine4 537532477
noncomputable def c4308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30c38cc3c3cb032cccb3f203c4f0c00c4f3000c0c3030300fd
noncomputable def c4308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4308t⟩
theorem c4308t_closed : every (GhostNGram.checkLocal c4308M c4308S 1) c4308t.values = true := by
  decide +kernel
noncomputable def c4308 : VerifiedNonhalting4 := ⟨c4308M,
  GhostNGram.check_neverHalts c4308M c4308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4308t_closed)⟩
noncomputable def c4309M : Machine 4 := unpackMachine4 537540477
noncomputable def c4309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc33ff03033c0c3cc3f3000c0c30f0c3cf0
noncomputable def c4309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f40f1f3c7ff1f0c4f31ff3003130c7f31
noncomputable def c4309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4309tll c4309tlr
noncomputable def c4309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfcbffdc0cb33233f7cfd3cf7f3d03f4ffd
noncomputable def c4309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3fc3b0ce0c3b30e3c3b3ce
noncomputable def c4309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c4309trl c4309trr
noncomputable def c4309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4309tl c4309tr
noncomputable def c4309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4309t⟩
theorem c4309tll_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309tll.values = true := by
  decide +kernel
theorem c4309tlr_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309tlr.values = true := by
  decide +kernel
theorem c4309tl_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4309tll c4309tlr (by decide +kernel) c4309tll_closed c4309tlr_closed
theorem c4309trl_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309trl.values = true := by
  decide +kernel
theorem c4309trr_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309trr.values = true := by
  decide +kernel
theorem c4309tr_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c4309trl c4309trr (by decide +kernel) c4309trl_closed c4309trr_closed
theorem c4309t_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4309tl c4309tr (by decide +kernel) c4309tl_closed c4309tr_closed
noncomputable def c4309 : VerifiedNonhalting4 := ⟨c4309M,
  GhostNGram.check_neverHalts c4309M c4309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4309t_closed)⟩
noncomputable def c4310M : Machine 4 := unpackMachine4 537572477
noncomputable def c4310tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c3cf00fc0f3000c0c30f0c3f30
noncomputable def c4310tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc43cc3030f0c3330fcc
noncomputable def c4310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c4310tll c4310tlr
noncomputable def c4310trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3c83fd0fc40fd33f4ffd
noncomputable def c4310trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3ce330f0ce0c3b30e03383ce
noncomputable def c4310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c4310trl c4310trr
noncomputable def c4310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4310tl c4310tr
noncomputable def c4310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4310t⟩
theorem c4310tll_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310tll.values = true := by
  decide +kernel
theorem c4310tlr_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310tlr.values = true := by
  decide +kernel
theorem c4310tl_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c4310tll c4310tlr (by decide +kernel) c4310tll_closed c4310tlr_closed
theorem c4310trl_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310trl.values = true := by
  decide +kernel
theorem c4310trr_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310trr.values = true := by
  decide +kernel
theorem c4310tr_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c4310trl c4310trr (by decide +kernel) c4310trl_closed c4310trr_closed
theorem c4310t_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4310tl c4310tr (by decide +kernel) c4310tl_closed c4310tr_closed
noncomputable def c4310 : VerifiedNonhalting4 := ⟨c4310M,
  GhostNGram.check_neverHalts c4310M c4310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4310t_closed)⟩
noncomputable def c4311M : Machine 4 := unpackMachine4 537580477
noncomputable def c4311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf130c4f313f30f0c3330031ffc3f30f3c3c3000c0c303cc0c0c
noncomputable def c4311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3cf38cc3cc3b00e0c3b0cec3cb032ccc83fd03f4cfd3ff73f2
noncomputable def c4311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4311tl c4311tr
noncomputable def c4311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4311t⟩
theorem c4311tl_closed : every (GhostNGram.checkLocal c4311M c4311S 1) c4311tl.values = true := by
  decide +kernel
theorem c4311tr_closed : every (GhostNGram.checkLocal c4311M c4311S 1) c4311tr.values = true := by
  decide +kernel
theorem c4311t_closed : every (GhostNGram.checkLocal c4311M c4311S 1) c4311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4311tl c4311tr (by decide +kernel) c4311tl_closed c4311tr_closed
noncomputable def c4311 : VerifiedNonhalting4 := ⟨c4311M,
  GhostNGram.check_neverHalts c4311M c4311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4311t_closed)⟩
noncomputable def c4312M : Machine 4 := unpackMachine4 537588477
noncomputable def c4312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f103f4c0c00c0c303cc0f0c
noncomputable def c4312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0f3f2cccb0f20fc830e
noncomputable def c4312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4312tl c4312tr
noncomputable def c4312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4312t⟩
theorem c4312tl_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312tl.values = true := by
  decide +kernel
theorem c4312tr_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312tr.values = true := by
  decide +kernel
theorem c4312t_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4312tl c4312tr (by decide +kernel) c4312tl_closed c4312tr_closed
noncomputable def c4312 : VerifiedNonhalting4 := ⟨c4312M,
  GhostNGram.check_neverHalts c4312M c4312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4312t_closed)⟩
noncomputable def c4313M : Machine 4 := unpackMachine4 537596477
noncomputable def c4313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f103f4c0c00c0c303cc0f0c
noncomputable def c4313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c30ecccb0f2cfc80c3
noncomputable def c4313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4313tl c4313tr
noncomputable def c4313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4313t⟩
theorem c4313tl_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313tl.values = true := by
  decide +kernel
theorem c4313tr_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313tr.values = true := by
  decide +kernel
theorem c4313t_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4313tl c4313tr (by decide +kernel) c4313tl_closed c4313tr_closed
noncomputable def c4313 : VerifiedNonhalting4 := ⟨c4313M,
  GhostNGram.check_neverHalts c4313M c4313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4313t_closed)⟩
noncomputable def c4314M : Machine 4 := unpackMachine4 540644477
noncomputable def c4314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc30c3b0f2cfc80c30cc8032c0c8f0c00c0c0c03c7332
noncomputable def c4314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4314t⟩
theorem c4314t_closed : every (GhostNGram.checkLocal c4314M c4314S 1) c4314t.values = true := by
  decide +kernel
noncomputable def c4314 : VerifiedNonhalting4 := ⟨c4314M,
  GhostNGram.check_neverHalts c4314M c4314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4314t_closed)⟩
noncomputable def c4315M : Machine 4 := unpackMachine4 543844477
noncomputable def c4315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3030ccc30c3b0f2cfc80030cc8032c0c8f0c00c0c0c03c7332
noncomputable def c4315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4315t⟩
theorem c4315t_closed : every (GhostNGram.checkLocal c4315M c4315S 1) c4315t.values = true := by
  decide +kernel
noncomputable def c4315 : VerifiedNonhalting4 := ⟨c4315M,
  GhostNGram.check_neverHalts c4315M c4315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4315t_closed)⟩
noncomputable def c4316M : Machine 4 := unpackMachine4 550252477
noncomputable def c4316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c03000cc033303cf0000c030300c3c0000c
noncomputable def c4316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc300cf800c30c30c033200f340032300c8003e
noncomputable def c4316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c4316tl c4316tr
noncomputable def c4316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c4316t⟩
theorem c4316tl_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316tl.values = true := by
  decide +kernel
theorem c4316tr_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316tr.values = true := by
  decide +kernel
theorem c4316t_closed : every (GhostNGram.checkLocal c4316M c4316S 2) c4316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c4316tl c4316tr (by decide +kernel) c4316tl_closed c4316tr_closed
noncomputable def c4316 : VerifiedNonhalting4 := ⟨c4316M,
  GhostNGram.check_neverHalts c4316M c4316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4316t_closed)⟩
noncomputable def c4317M : Machine 4 := unpackMachine4 550260477
noncomputable def c4317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8cc303343cdc0c803103c4cf000c0c30303000d
noncomputable def c4317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4317t⟩
theorem c4317t_closed : every (GhostNGram.checkLocal c4317M c4317S 1) c4317t.values = true := by
  decide +kernel
noncomputable def c4317 : VerifiedNonhalting4 := ⟨c4317M,
  GhostNGram.check_neverHalts c4317M c4317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4317t_closed)⟩
noncomputable def c4318M : Machine 4 := unpackMachine4 550268477
noncomputable def c4318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c0c833e03f80f100c0cf030303cd
noncomputable def c4318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4318t⟩
theorem c4318t_closed : every (GhostNGram.checkLocal c4318M c4318S 1) c4318t.values = true := by
  decide +kernel
noncomputable def c4318 : VerifiedNonhalting4 := ⟨c4318M,
  GhostNGram.check_neverHalts c4318M c4318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4318t_closed)⟩
noncomputable def c4319M : Machine 4 := unpackMachine4 550292477
noncomputable def c4319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30cf8cc3c3cb032cccb3f203c4c0c3c30cf000c03303fc03cd
noncomputable def c4319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4319t⟩
theorem c4319t_closed : every (GhostNGram.checkLocal c4319M c4319S 1) c4319t.values = true := by
  decide +kernel
noncomputable def c4319 : VerifiedNonhalting4 := ⟨c4319M,
  GhostNGram.check_neverHalts c4319M c4319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4319t_closed)⟩
noncomputable def c4320M : Machine 4 := unpackMachine4 550300477
noncomputable def c4320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c3cdc0c833e303033100c0cf03fc00f1
noncomputable def c4320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4320t⟩
theorem c4320t_closed : every (GhostNGram.checkLocal c4320M c4320S 1) c4320t.values = true := by
  decide +kernel
noncomputable def c4320 : VerifiedNonhalting4 := ⟨c4320M,
  GhostNGram.check_neverHalts c4320M c4320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4320t_closed)⟩
noncomputable def c4321M : Machine 4 := unpackMachine4 550308477
noncomputable def c4321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c0c3330f3f2cccb0f20cfb03203c43cd303003033c0ff03c30332
noncomputable def c4321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4321t⟩
theorem c4321t_closed : every (GhostNGram.checkLocal c4321M c4321S 1) c4321t.values = true := by
  decide +kernel
noncomputable def c4321 : VerifiedNonhalting4 := ⟨c4321M,
  GhostNGram.check_neverHalts c4321M c4321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4321t_closed)⟩
noncomputable def c4322M : Machine 4 := unpackMachine4 550316477
noncomputable def c4322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203c43cd00c8c0c00c0cf03fc0f0c
noncomputable def c4322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330c33ecccb0f2cfc8303
noncomputable def c4322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4322tl c4322tr
noncomputable def c4322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4322t⟩
theorem c4322tl_closed : every (GhostNGram.checkLocal c4322M c4322S 1) c4322tl.values = true := by
  decide +kernel
theorem c4322tr_closed : every (GhostNGram.checkLocal c4322M c4322S 1) c4322tr.values = true := by
  decide +kernel
theorem c4322t_closed : every (GhostNGram.checkLocal c4322M c4322S 1) c4322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4322tl c4322tr (by decide +kernel) c4322tl_closed c4322tr_closed
noncomputable def c4322 : VerifiedNonhalting4 := ⟨c4322M,
  GhostNGram.check_neverHalts c4322M c4322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4322t_closed)⟩
noncomputable def c4323M : Machine 4 := unpackMachine4 550332477
noncomputable def c4323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c33eccfb0320ff73fdc0f80fd03c70f1303003030c0cf033330fd
noncomputable def c4323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4323t⟩
theorem c4323t_closed : every (GhostNGram.checkLocal c4323M c4323S 1) c4323t.values = true := by
  decide +kernel
noncomputable def c4323 : VerifiedNonhalting4 := ⟨c4323M,
  GhostNGram.check_neverHalts c4323M c4323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4323t_closed)⟩
noncomputable def c4324M : Machine 4 := unpackMachine4 550340477
noncomputable def c4324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0c0c
noncomputable def c4324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33cfbf3e330f0320ff4ffdfff433e
noncomputable def c4324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4324tl c4324tr
noncomputable def c4324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4324t⟩
theorem c4324tl_closed : every (GhostNGram.checkLocal c4324M c4324S 1) c4324tl.values = true := by
  decide +kernel
theorem c4324tr_closed : every (GhostNGram.checkLocal c4324M c4324S 1) c4324tr.values = true := by
  decide +kernel
theorem c4324t_closed : every (GhostNGram.checkLocal c4324M c4324S 1) c4324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4324tl c4324tr (by decide +kernel) c4324tl_closed c4324tr_closed
noncomputable def c4324 : VerifiedNonhalting4 := ⟨c4324M,
  GhostNGram.check_neverHalts c4324M c4324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4324t_closed)⟩
noncomputable def c4325M : Machine 4 := unpackMachine4 550348477
noncomputable def c4325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f10ff4c0c00c0cf0f3c3c0c
noncomputable def c4325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fcfe330ff3ec0c833e3cf8cfe
noncomputable def c4325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4325tl c4325tr
noncomputable def c4325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4325t⟩
theorem c4325tl_closed : every (GhostNGram.checkLocal c4325M c4325S 1) c4325tl.values = true := by
  decide +kernel
theorem c4325tr_closed : every (GhostNGram.checkLocal c4325M c4325S 1) c4325tr.values = true := by
  decide +kernel
theorem c4325t_closed : every (GhostNGram.checkLocal c4325M c4325S 1) c4325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4325tl c4325tr (by decide +kernel) c4325tl_closed c4325tr_closed
noncomputable def c4325 : VerifiedNonhalting4 := ⟨c4325M,
  GhostNGram.check_neverHalts c4325M c4325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4325t_closed)⟩
noncomputable def c4326M : Machine 4 := unpackMachine4 550372477
noncomputable def c4326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c4326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4fccf3303cccf33fcc
noncomputable def c4326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c4326tll c4326tlr
noncomputable def c4326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ff7ffdc0c83fdffc40fdc3f73fd
noncomputable def c4326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc30ffb3fe330c0feccf8f3efcfb0fe
noncomputable def c4326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c4326trl c4326trr
noncomputable def c4326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4326tl c4326tr
noncomputable def c4326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4326t⟩
theorem c4326tll_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326tll.values = true := by
  decide +kernel
theorem c4326tlr_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326tlr.values = true := by
  decide +kernel
theorem c4326tl_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c4326tll c4326tlr (by decide +kernel) c4326tll_closed c4326tlr_closed
theorem c4326trl_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326trl.values = true := by
  decide +kernel
theorem c4326trr_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326trr.values = true := by
  decide +kernel
theorem c4326tr_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c4326trl c4326trr (by decide +kernel) c4326trl_closed c4326trr_closed
theorem c4326t_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4326tl c4326tr (by decide +kernel) c4326tl_closed c4326tr_closed
noncomputable def c4326 : VerifiedNonhalting4 := ⟨c4326M,
  GhostNGram.check_neverHalts c4326M c4326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4326t_closed)⟩
noncomputable def c4327M : Machine 4 := unpackMachine4 550380477
noncomputable def c4327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc40f13f33fccc3c4cccffc0c0cf3c003030c0cf03fc3ccc
noncomputable def c4327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f3fe330ff3eccf8f3ec3fb03efff7032cff40fdc3f43fd3ff433e
noncomputable def c4327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4327tl c4327tr
noncomputable def c4327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4327t⟩
theorem c4327tl_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327tl.values = true := by
  decide +kernel
theorem c4327tr_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327tr.values = true := by
  decide +kernel
theorem c4327t_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4327tl c4327tr (by decide +kernel) c4327tl_closed c4327tr_closed
noncomputable def c4327 : VerifiedNonhalting4 := ⟨c4327M,
  GhostNGram.check_neverHalts c4327M c4327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4327t_closed)⟩
noncomputable def c4328M : Machine 4 := unpackMachine4 550388477
noncomputable def c4328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c43fdc0c8c0c00c0cf03fc0f0c
noncomputable def c4328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c33ec3c83f2cfc80c3
noncomputable def c4328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4328tl c4328tr
noncomputable def c4328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4328t⟩
theorem c4328tl_closed : every (GhostNGram.checkLocal c4328M c4328S 1) c4328tl.values = true := by
  decide +kernel
theorem c4328tr_closed : every (GhostNGram.checkLocal c4328M c4328S 1) c4328tr.values = true := by
  decide +kernel
theorem c4328t_closed : every (GhostNGram.checkLocal c4328M c4328S 1) c4328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4328tl c4328tr (by decide +kernel) c4328tl_closed c4328tr_closed
noncomputable def c4328 : VerifiedNonhalting4 := ⟨c4328M,
  GhostNGram.check_neverHalts c4328M c4328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4328t_closed)⟩
noncomputable def c4329M : Machine 4 := unpackMachine4 550396477
noncomputable def c4329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10ff4c0c00c0cf03fc0f0c
noncomputable def c4329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c33ecccb0f2cfc80c3
noncomputable def c4329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4329tl c4329tr
noncomputable def c4329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4329t⟩
theorem c4329tl_closed : every (GhostNGram.checkLocal c4329M c4329S 1) c4329tl.values = true := by
  decide +kernel
theorem c4329tr_closed : every (GhostNGram.checkLocal c4329M c4329S 1) c4329tr.values = true := by
  decide +kernel
theorem c4329t_closed : every (GhostNGram.checkLocal c4329M c4329S 1) c4329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4329tl c4329tr (by decide +kernel) c4329tl_closed c4329tr_closed
noncomputable def c4329 : VerifiedNonhalting4 := ⟨c4329M,
  GhostNGram.check_neverHalts c4329M c4329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4329t_closed)⟩
noncomputable def c4330M : Machine 4 := unpackMachine4 553444477
noncomputable def c4330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc30cf8f3efcf8cf1f3c7c0c00c0c0c03c7032
noncomputable def c4330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4330t⟩
theorem c4330t_closed : every (GhostNGram.checkLocal c4330M c4330S 1) c4330t.values = true := by
  decide +kernel
noncomputable def c4330 : VerifiedNonhalting4 := ⟨c4330M,
  GhostNGram.check_neverHalts c4330M c4330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4330t_closed)⟩
noncomputable def c4331M : Machine 4 := unpackMachine4 8236644477
noncomputable def c4331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cfc33fc8cf2cfc833eccc80f1c0c8c0c00c03303c330f2
noncomputable def c4331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4331t⟩
theorem c4331t_closed : every (GhostNGram.checkLocal c4331M c4331S 1) c4331t.values = true := by
  decide +kernel
noncomputable def c4331 : VerifiedNonhalting4 := ⟨c4331M,
  GhostNGram.check_neverHalts c4331M c4331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4331t_closed)⟩
noncomputable def c4332M : Machine 4 := unpackMachine4 21036644477
noncomputable def c4332tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85de0000e0800000ea69601500000e0800000032810001598ca06ef78000382bc2003ce170a8b80f383c842003ce170002800040c000000006000001eb3180000a7acd03117800f385c
noncomputable def c4332tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x210b80079bfbc2e001e6fc00000f59b72a2e001df58002800752345de001e6fef080007bce45e0001ef380068007aaa842e0001e7af0b800079e8420001ef3805400f5bce
noncomputable def c4332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1200309143454) c4332tl c4332tr
noncomputable def c4332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7acc0038000), (unpackWindows 10 3 5 0x2f0bc2172a2e8bc2f08421045de02a00028000), c4332t⟩
theorem c4332tl_closed : every (GhostNGram.checkLocal c4332M c4332S 2) c4332tl.values = true := by
  decide +kernel
theorem c4332tr_closed : every (GhostNGram.checkLocal c4332M c4332S 2) c4332tr.values = true := by
  decide +kernel
theorem c4332t_closed : every (GhostNGram.checkLocal c4332M c4332S 2) c4332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1200309143454) c4332tl c4332tr (by decide +kernel) c4332tl_closed c4332tr_closed
noncomputable def c4332 : VerifiedNonhalting4 := ⟨c4332M,
  GhostNGram.check_neverHalts c4332M c4332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4332t_closed)⟩
noncomputable def c4333M : Machine 4 := unpackMachine4 559844477
noncomputable def c4333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xcf8cc303c40303033032
noncomputable def c4333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4333t⟩
theorem c4333t_closed : every (GhostNGram.checkLocal c4333M c4333S 1) c4333t.values = true := by
  decide +kernel
noncomputable def c4333 : VerifiedNonhalting4 := ⟨c4333M,
  GhostNGram.check_neverHalts c4333M c4333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4333t_closed)⟩
noncomputable def c4334M : Machine 4 := unpackMachine4 566252477
noncomputable def c4334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc43cd3f30ccc0f300f13c30ff03030cf000c00f00fc00cc
noncomputable def c4334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0c3fe03fb0fecffb03e0cfb3f2cccb0f200fb33e
noncomputable def c4334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4334tl c4334tr
noncomputable def c4334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4334t⟩
theorem c4334tl_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334tl.values = true := by
  decide +kernel
theorem c4334tr_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334tr.values = true := by
  decide +kernel
theorem c4334t_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4334tl c4334tr (by decide +kernel) c4334tl_closed c4334tr_closed
noncomputable def c4334 : VerifiedNonhalting4 := ⟨c4334M,
  GhostNGram.check_neverHalts c4334M c4334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4334t_closed)⟩
noncomputable def c4335M : Machine 4 := unpackMachine4 566260477
noncomputable def c4335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f100c4ccc3f303313030cf03fc0f3000c0c3003c0f0c
noncomputable def c4335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3c3f833eccfb3fecfcb332c3c83cd0c340cdc0cb03e
noncomputable def c4335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c4335tl c4335tr
noncomputable def c4335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4335t⟩
theorem c4335tl_closed : every (GhostNGram.checkLocal c4335M c4335S 1) c4335tl.values = true := by
  decide +kernel
theorem c4335tr_closed : every (GhostNGram.checkLocal c4335M c4335S 1) c4335tr.values = true := by
  decide +kernel
theorem c4335t_closed : every (GhostNGram.checkLocal c4335M c4335S 1) c4335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c4335tl c4335tr (by decide +kernel) c4335tl_closed c4335tr_closed
noncomputable def c4335 : VerifiedNonhalting4 := ⟨c4335M,
  GhostNGram.check_neverHalts c4335M c4335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4335t_closed)⟩
noncomputable def c4336M : Machine 4 := unpackMachine4 566268477
noncomputable def c4336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43cd3330fcc03c4ff03030cf000c00f00fc0f0c
noncomputable def c4336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3c3f83fecff833eccfb3f2cccb0f2c0f80fe
noncomputable def c4336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4336tl c4336tr
noncomputable def c4336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4336t⟩
theorem c4336tl_closed : every (GhostNGram.checkLocal c4336M c4336S 1) c4336tl.values = true := by
  decide +kernel
theorem c4336tr_closed : every (GhostNGram.checkLocal c4336M c4336S 1) c4336tr.values = true := by
  decide +kernel
theorem c4336t_closed : every (GhostNGram.checkLocal c4336M c4336S 1) c4336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4336tl c4336tr (by decide +kernel) c4336tl_closed c4336tr_closed
noncomputable def c4336 : VerifiedNonhalting4 := ⟨c4336M,
  GhostNGram.check_neverHalts c4336M c4336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4336t_closed)⟩
noncomputable def c4337M : Machine 4 := unpackMachine4 566292477
noncomputable def c4337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4f0c3330fcc33c0ff000c033003c0c0c
noncomputable def c4337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f33ec3fb3fecfcb03ec0cb332c3c833e
noncomputable def c4337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4337tl c4337tr
noncomputable def c4337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4337t⟩
theorem c4337tl_closed : every (GhostNGram.checkLocal c4337M c4337S 1) c4337tl.values = true := by
  decide +kernel
theorem c4337tr_closed : every (GhostNGram.checkLocal c4337M c4337S 1) c4337tr.values = true := by
  decide +kernel
theorem c4337t_closed : every (GhostNGram.checkLocal c4337M c4337S 1) c4337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4337tl c4337tr (by decide +kernel) c4337tl_closed c4337tr_closed
noncomputable def c4337 : VerifiedNonhalting4 := ⟨c4337M,
  GhostNGram.check_neverHalts c4337M c4337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4337t_closed)⟩
noncomputable def c4338M : Machine 4 := unpackMachine4 566300477
noncomputable def c4338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ccc3f303313fc0c0c00c00f033c0f0c
noncomputable def c4338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f33ec3fb3fecfcb03ec0cb332c3c833e
noncomputable def c4338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4338tl c4338tr
noncomputable def c4338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4338t⟩
theorem c4338tl_closed : every (GhostNGram.checkLocal c4338M c4338S 1) c4338tl.values = true := by
  decide +kernel
theorem c4338tr_closed : every (GhostNGram.checkLocal c4338M c4338S 1) c4338tr.values = true := by
  decide +kernel
theorem c4338t_closed : every (GhostNGram.checkLocal c4338M c4338S 1) c4338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4338tl c4338tr (by decide +kernel) c4338tl_closed c4338tr_closed
noncomputable def c4338 : VerifiedNonhalting4 := ⟨c4338M,
  GhostNGram.check_neverHalts c4338M c4338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4338t_closed)⟩
noncomputable def c4339M : Machine 4 := unpackMachine4 566308477
noncomputable def c4339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370323f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c4339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0fecff80c3c0f833ecccb0f2cfcb33e
noncomputable def c4339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4339tl c4339tr
noncomputable def c4339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4339t⟩
theorem c4339tl_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339tl.values = true := by
  decide +kernel
theorem c4339tr_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339tr.values = true := by
  decide +kernel
theorem c4339t_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4339tl c4339tr (by decide +kernel) c4339tl_closed c4339tr_closed
noncomputable def c4339 : VerifiedNonhalting4 := ⟨c4339M,
  GhostNGram.check_neverHalts c4339M c4339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4339t_closed)⟩
noncomputable def c4340M : Machine 4 := unpackMachine4 566316477
noncomputable def c4340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c83f13f300f10f34c0c3c30cf000c00f03fc0ccc
noncomputable def c4340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3cff8303030c33eccfb3f2cccb0f2c0fb0fe
noncomputable def c4340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4340tl c4340tr
noncomputable def c4340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4340t⟩
theorem c4340tl_closed : every (GhostNGram.checkLocal c4340M c4340S 1) c4340tl.values = true := by
  decide +kernel
theorem c4340tr_closed : every (GhostNGram.checkLocal c4340M c4340S 1) c4340tr.values = true := by
  decide +kernel
theorem c4340t_closed : every (GhostNGram.checkLocal c4340M c4340S 1) c4340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4340tl c4340tr (by decide +kernel) c4340tl_closed c4340tr_closed
noncomputable def c4340 : VerifiedNonhalting4 := ⟨c4340M,
  GhostNGram.check_neverHalts c4340M c4340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4340t_closed)⟩
noncomputable def c4341M : Machine 4 := unpackMachine4 566332477
noncomputable def c4341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10ff4ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c4341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0fecff8cc3c0f833ecccb0f2cfcb33e
noncomputable def c4341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4341tl c4341tr
noncomputable def c4341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4341t⟩
theorem c4341tl_closed : every (GhostNGram.checkLocal c4341M c4341S 1) c4341tl.values = true := by
  decide +kernel
theorem c4341tr_closed : every (GhostNGram.checkLocal c4341M c4341S 1) c4341tr.values = true := by
  decide +kernel
theorem c4341t_closed : every (GhostNGram.checkLocal c4341M c4341S 1) c4341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4341tl c4341tr (by decide +kernel) c4341tl_closed c4341tr_closed
noncomputable def c4341 : VerifiedNonhalting4 := ⟨c4341M,
  GhostNGram.check_neverHalts c4341M c4341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4341t_closed)⟩
noncomputable def c4342M : Machine 4 := unpackMachine4 566340477
noncomputable def c4342tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c3c30ff0ffc0c0c03c0cf000c3c30fcc3cf0
noncomputable def c4342tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1ffc7f3103c7cf13f33fcc0330cccf333c31
noncomputable def c4342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c4342tll c4342tlr
noncomputable def c4342trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200fb032cccb0f20ff4ffdfcf4cfdf3f7ffd
noncomputable def c4342trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3fcfb0fe0cfb33e3cfb3fe
noncomputable def c4342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4342trl c4342trr
noncomputable def c4342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4342tl c4342tr
noncomputable def c4342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4342t⟩
theorem c4342tll_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342tll.values = true := by
  decide +kernel
theorem c4342tlr_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342tlr.values = true := by
  decide +kernel
theorem c4342tl_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c4342tll c4342tlr (by decide +kernel) c4342tll_closed c4342tlr_closed
theorem c4342trl_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342trl.values = true := by
  decide +kernel
theorem c4342trr_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342trr.values = true := by
  decide +kernel
theorem c4342tr_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4342trl c4342trr (by decide +kernel) c4342trl_closed c4342trr_closed
theorem c4342t_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4342tl c4342tr (by decide +kernel) c4342tl_closed c4342tr_closed
noncomputable def c4342 : VerifiedNonhalting4 := ⟨c4342M,
  GhostNGram.check_neverHalts c4342M c4342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4342t_closed)⟩
noncomputable def c4343M : Machine 4 := unpackMachine4 566348477
noncomputable def c4343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff703203c43cc3f303f13c30ff03030cf000c00f00fc0ccc
noncomputable def c4343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0f3fe33f83fe3ffb33e03fb03ec3cb3f20cfb0fe
noncomputable def c4343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4343tl c4343tr
noncomputable def c4343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4343t⟩
theorem c4343tl_closed : every (GhostNGram.checkLocal c4343M c4343S 1) c4343tl.values = true := by
  decide +kernel
theorem c4343tr_closed : every (GhostNGram.checkLocal c4343M c4343S 1) c4343tr.values = true := by
  decide +kernel
theorem c4343t_closed : every (GhostNGram.checkLocal c4343M c4343S 1) c4343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4343tl c4343tr (by decide +kernel) c4343tl_closed c4343tr_closed
noncomputable def c4343 : VerifiedNonhalting4 := ⟨c4343M,
  GhostNGram.check_neverHalts c4343M c4343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4343t_closed)⟩
noncomputable def c4344M : Machine 4 := unpackMachine4 566372477
noncomputable def c4344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4f0c3330fcc0fc0ff000c00f033c0c0c
noncomputable def c4344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f33ec3fb3fecfcb03ec0cb332c3c833e
noncomputable def c4344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4344tl c4344tr
noncomputable def c4344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4344t⟩
theorem c4344tl_closed : every (GhostNGram.checkLocal c4344M c4344S 1) c4344tl.values = true := by
  decide +kernel
theorem c4344tr_closed : every (GhostNGram.checkLocal c4344M c4344S 1) c4344tr.values = true := by
  decide +kernel
theorem c4344t_closed : every (GhostNGram.checkLocal c4344M c4344S 1) c4344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4344tl c4344tr (by decide +kernel) c4344tl_closed c4344tr_closed
noncomputable def c4344 : VerifiedNonhalting4 := ⟨c4344M,
  GhostNGram.check_neverHalts c4344M c4344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4344t_closed)⟩
noncomputable def c4345M : Machine 4 := unpackMachine4 566380477
noncomputable def c4345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10ff4ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c4345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0fecff8cc3c0f833ecccb0f2cfcb33e
noncomputable def c4345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4345tl c4345tr
noncomputable def c4345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4345t⟩
theorem c4345tl_closed : every (GhostNGram.checkLocal c4345M c4345S 1) c4345tl.values = true := by
  decide +kernel
theorem c4345tr_closed : every (GhostNGram.checkLocal c4345M c4345S 1) c4345tr.values = true := by
  decide +kernel
theorem c4345t_closed : every (GhostNGram.checkLocal c4345M c4345S 1) c4345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4345tl c4345tr (by decide +kernel) c4345tl_closed c4345tr_closed
noncomputable def c4345 : VerifiedNonhalting4 := ⟨c4345M,
  GhostNGram.check_neverHalts c4345M c4345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4345t_closed)⟩
noncomputable def c4346M : Machine 4 := unpackMachine4 566388477
noncomputable def c4346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320cc83f13f300f10ff4c0c3c30cf000c00f03fc0ccc
noncomputable def c4346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3cff80c3330c33eccfb3f2c3c83f2c0fb0fe
noncomputable def c4346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4346tl c4346tr
noncomputable def c4346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4346t⟩
theorem c4346tl_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346tl.values = true := by
  decide +kernel
theorem c4346tr_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346tr.values = true := by
  decide +kernel
theorem c4346t_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4346tl c4346tr (by decide +kernel) c4346tl_closed c4346tr_closed
noncomputable def c4346 : VerifiedNonhalting4 := ⟨c4346M,
  GhostNGram.check_neverHalts c4346M c4346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4346t_closed)⟩
noncomputable def c4347M : Machine 4 := unpackMachine4 566396477
noncomputable def c4347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff70323f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c4347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3cff80c3330c33eccfb3f2cccb0f2c0fb0fe
noncomputable def c4347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4347tl c4347tr
noncomputable def c4347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4347t⟩
theorem c4347tl_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347tl.values = true := by
  decide +kernel
theorem c4347tr_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347tr.values = true := by
  decide +kernel
theorem c4347t_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4347tl c4347tr (by decide +kernel) c4347tl_closed c4347tr_closed
noncomputable def c4347 : VerifiedNonhalting4 := ⟨c4347M,
  GhostNGram.check_neverHalts c4347M c4347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4347t_closed)⟩
noncomputable def c4348M : Machine 4 := unpackMachine4 569444477
noncomputable def c4348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0f2cfc833e03c703200c0c0c3c33332
noncomputable def c4348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4348t⟩
theorem c4348t_closed : every (GhostNGram.checkLocal c4348M c4348S 1) c4348t.values = true := by
  decide +kernel
noncomputable def c4348 : VerifiedNonhalting4 := ⟨c4348M,
  GhostNGram.check_neverHalts c4348M c4348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4348t_closed)⟩
noncomputable def c4349M : Machine 4 := unpackMachine4 572644477
noncomputable def c4349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3330c3c30cfb0f2cfc80c3cccb0320cc8f0c00c0c0c03c40f2
noncomputable def c4349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4349t⟩
theorem c4349t_closed : every (GhostNGram.checkLocal c4349M c4349S 1) c4349t.values = true := by
  decide +kernel
noncomputable def c4349 : VerifiedNonhalting4 := ⟨c4349M,
  GhostNGram.check_neverHalts c4349M c4349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4349t_closed)⟩
noncomputable def c4350M : Machine 4 := unpackMachine4 575844477
noncomputable def c4350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0c33ec3cb3f2030f0320cc8f0c00c0c0c03c7332
noncomputable def c4350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4350t⟩
theorem c4350t_closed : every (GhostNGram.checkLocal c4350M c4350S 1) c4350t.values = true := by
  decide +kernel
noncomputable def c4350 : VerifiedNonhalting4 := ⟨c4350M,
  GhostNGram.check_neverHalts c4350M c4350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4350t_closed)⟩
noncomputable def c4351M : Machine 4 := unpackMachine4 3139044477
noncomputable def c4351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x330c30f03c40303033032
noncomputable def c4351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4351t⟩
theorem c4351t_closed : every (GhostNGram.checkLocal c4351M c4351S 1) c4351t.values = true := by
  decide +kernel
noncomputable def c4351 : VerifiedNonhalting4 := ⟨c4351M,
  GhostNGram.check_neverHalts c4351M c4351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4351t_closed)⟩
noncomputable def c4352M : Machine 4 := unpackMachine4 8259044477
noncomputable def c4352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30c3f0f2cfc8cc303c703200c0c0c3c33332
noncomputable def c4352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4352t⟩
theorem c4352t_closed : every (GhostNGram.checkLocal c4352M c4352S 1) c4352t.values = true := by
  decide +kernel
noncomputable def c4352 : VerifiedNonhalting4 := ⟨c4352M,
  GhostNGram.check_neverHalts c4352M c4352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4352t_closed)⟩
noncomputable def c4353M : Machine 4 := unpackMachine4 9539052477
noncomputable def c4353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb03200c40f10334c0c0c30f3000c0c300030f0c
noncomputable def c4353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c30f030ccc30f0f3f2000f0f2ccc80f20fc8303
noncomputable def c4353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4353tl c4353tr
noncomputable def c4353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4353t⟩
theorem c4353tl_closed : every (GhostNGram.checkLocal c4353M c4353S 1) c4353tl.values = true := by
  decide +kernel
theorem c4353tr_closed : every (GhostNGram.checkLocal c4353M c4353S 1) c4353tr.values = true := by
  decide +kernel
theorem c4353t_closed : every (GhostNGram.checkLocal c4353M c4353S 1) c4353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4353tl c4353tr (by decide +kernel) c4353tl_closed c4353tr_closed
noncomputable def c4353 : VerifiedNonhalting4 := ⟨c4353M,
  GhostNGram.check_neverHalts c4353M c4353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4353t_closed)⟩
noncomputable def c4354M : Machine 4 := unpackMachine4 9539060477
noncomputable def c4354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0ccd300c830c3030c400f1000c033300c030030d
noncomputable def c4354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c4354t⟩
theorem c4354t_closed : every (GhostNGram.checkLocal c4354M c4354S 2) c4354t.values = true := by
  decide +kernel
noncomputable def c4354 : VerifiedNonhalting4 := ⟨c4354M,
  GhostNGram.check_neverHalts c4354M c4354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4354t_closed)⟩
noncomputable def c4355M : Machine 4 := unpackMachine4 9539092477
noncomputable def c4355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccc33f0f0f2c0cb332cfc80f13c300313cc003030c033030300cd
noncomputable def c4355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4355t⟩
theorem c4355t_closed : every (GhostNGram.checkLocal c4355M c4355S 1) c4355t.values = true := by
  decide +kernel
noncomputable def c4355 : VerifiedNonhalting4 := ⟨c4355M,
  GhostNGram.check_neverHalts c4355M c4355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4355t_closed)⟩
noncomputable def c4356M : Machine 4 := unpackMachine4 9539108477
noncomputable def c4356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f10334c0c00c0c303cc0f0c
noncomputable def c4356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f030ccc33f0c003cccb0f2cfc8303
noncomputable def c4356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4356tl c4356tr
noncomputable def c4356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4356t⟩
theorem c4356tl_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356tl.values = true := by
  decide +kernel
theorem c4356tr_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356tr.values = true := by
  decide +kernel
theorem c4356t_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4356tl c4356tr (by decide +kernel) c4356tl_closed c4356tr_closed
noncomputable def c4356 : VerifiedNonhalting4 := ⟨c4356M,
  GhostNGram.check_neverHalts c4356M c4356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4356t_closed)⟩
noncomputable def c4357M : Machine 4 := unpackMachine4 9539132477
noncomputable def c4357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f330cfc3c3cb032cccb3f203c4f0c00c4f3000c0c3030300fd
noncomputable def c4357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4357t⟩
theorem c4357t_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357t.values = true := by
  decide +kernel
noncomputable def c4357 : VerifiedNonhalting4 := ⟨c4357M,
  GhostNGram.check_neverHalts c4357M c4357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4357t_closed)⟩
noncomputable def c4358M : Machine 4 := unpackMachine4 9539140477
noncomputable def c4358tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c4300cfc030f0f0000c3f0300ccc3f0f0
noncomputable def c4358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f7f03d030f400f10ccc4f331fccc4f0f1
noncomputable def c4358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c4358tll c4358tlr
noncomputable def c4358trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff433fd3cff7f0fdff0f4333d3c3f40cfd
noncomputable def c4358trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3c330f3cc3ff0c3f00c830c33c30c030f
noncomputable def c4358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4358trl c4358trr
noncomputable def c4358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c4358tl c4358tr
noncomputable def c4358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4358t⟩
theorem c4358tll_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358tll.values = true := by
  decide +kernel
theorem c4358tlr_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358tlr.values = true := by
  decide +kernel
theorem c4358tl_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c4358tll c4358tlr (by decide +kernel) c4358tll_closed c4358tlr_closed
theorem c4358trl_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358trl.values = true := by
  decide +kernel
theorem c4358trr_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358trr.values = true := by
  decide +kernel
theorem c4358tr_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4358trl c4358trr (by decide +kernel) c4358trl_closed c4358trr_closed
theorem c4358t_closed : every (GhostNGram.checkLocal c4358M c4358S 2) c4358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c4358tl c4358tr (by decide +kernel) c4358tl_closed c4358tr_closed
noncomputable def c4358 : VerifiedNonhalting4 := ⟨c4358M,
  GhostNGram.check_neverHalts c4358M c4358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4358t_closed)⟩
noncomputable def c4359M : Machine 4 := unpackMachine4 9539188477
noncomputable def c4359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f103f4c0c00c0c303cc0f0c
noncomputable def c4359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330c3c33f0c003c3c83f2cfc8303
noncomputable def c4359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4359tl c4359tr
noncomputable def c4359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4359t⟩
theorem c4359tl_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359tl.values = true := by
  decide +kernel
theorem c4359tr_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359tr.values = true := by
  decide +kernel
theorem c4359t_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4359tl c4359tr (by decide +kernel) c4359tl_closed c4359tr_closed
noncomputable def c4359 : VerifiedNonhalting4 := ⟨c4359M,
  GhostNGram.check_neverHalts c4359M c4359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4359t_closed)⟩
noncomputable def c4360M : Machine 4 := unpackMachine4 10819044477
noncomputable def c4360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f330cfc30c0f3f2000c0c3ccc8032c0c8f0c00c0c0c03c70f2
noncomputable def c4360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4360t⟩
theorem c4360t_closed : every (GhostNGram.checkLocal c4360M c4360S 1) c4360t.values = true := by
  decide +kernel
noncomputable def c4360 : VerifiedNonhalting4 := ⟨c4360M,
  GhostNGram.check_neverHalts c4360M c4360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4360t_closed)⟩
noncomputable def c4361M : Machine 4 := unpackMachine4 14659060477
noncomputable def c4361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330c33f03343cdc0c803103c4cf000c0c30303000d
noncomputable def c4361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4361t⟩
theorem c4361t_closed : every (GhostNGram.checkLocal c4361M c4361S 1) c4361t.values = true := by
  decide +kernel
noncomputable def c4361 : VerifiedNonhalting4 := ⟨c4361M,
  GhostNGram.check_neverHalts c4361M c4361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4361t_closed)⟩
noncomputable def c4362M : Machine 4 := unpackMachine4 14659076477
noncomputable def c4362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c8cc30cfc0f100c0cf030303cd
noncomputable def c4362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4362t⟩
theorem c4362t_closed : every (GhostNGram.checkLocal c4362M c4362S 1) c4362t.values = true := by
  decide +kernel
noncomputable def c4362 : VerifiedNonhalting4 := ⟨c4362M,
  GhostNGram.check_neverHalts c4362M c4362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4362t_closed)⟩
noncomputable def c4363M : Machine 4 := unpackMachine4 14659092477
noncomputable def c4363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f330cfc3c3cb032cccb3f203c4c0c3c30cf000c03303fc03cd
noncomputable def c4363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4363t⟩
theorem c4363t_closed : every (GhostNGram.checkLocal c4363M c4363S 1) c4363t.values = true := by
  decide +kernel
noncomputable def c4363 : VerifiedNonhalting4 := ⟨c4363M,
  GhostNGram.check_neverHalts c4363M c4363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4363t_closed)⟩
noncomputable def c4364M : Machine 4 := unpackMachine4 14659108477
noncomputable def c4364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c43cdc0c8c0c00c0cf03fc0f0c
noncomputable def c4364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0c303c3cb3f2000c0c3
noncomputable def c4364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4364tl c4364tr
noncomputable def c4364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4364t⟩
theorem c4364tl_closed : every (GhostNGram.checkLocal c4364M c4364S 1) c4364tl.values = true := by
  decide +kernel
theorem c4364tr_closed : every (GhostNGram.checkLocal c4364M c4364S 1) c4364tr.values = true := by
  decide +kernel
theorem c4364t_closed : every (GhostNGram.checkLocal c4364M c4364S 1) c4364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4364tl c4364tr (by decide +kernel) c4364tl_closed c4364tr_closed
noncomputable def c4364 : VerifiedNonhalting4 := ⟨c4364M,
  GhostNGram.check_neverHalts c4364M c4364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4364t_closed)⟩
noncomputable def c4365M : Machine 4 := unpackMachine4 14659140477
noncomputable def c4365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0c0c
noncomputable def c4365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff30c33f3cff0320ff4ffdfff4cc3
noncomputable def c4365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4365tl c4365tr
noncomputable def c4365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4365t⟩
theorem c4365tl_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365tl.values = true := by
  decide +kernel
theorem c4365tr_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365tr.values = true := by
  decide +kernel
theorem c4365t_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4365tl c4365tr (by decide +kernel) c4365tl_closed c4365tr_closed
noncomputable def c4365 : VerifiedNonhalting4 := ⟨c4365M,
  GhostNGram.check_neverHalts c4365M c4365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4365t_closed)⟩
noncomputable def c4366M : Machine 4 := unpackMachine4 14659156477
noncomputable def c4366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f10ff4c0c00c0cf0f3c3c0c
noncomputable def c4366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33fc0c8cc3f30cf3f
noncomputable def c4366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4366tl c4366tr
noncomputable def c4366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4366t⟩
theorem c4366tl_closed : every (GhostNGram.checkLocal c4366M c4366S 1) c4366tl.values = true := by
  decide +kernel
theorem c4366tr_closed : every (GhostNGram.checkLocal c4366M c4366S 1) c4366tr.values = true := by
  decide +kernel
theorem c4366t_closed : every (GhostNGram.checkLocal c4366M c4366S 1) c4366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4366tl c4366tr (by decide +kernel) c4366tl_closed c4366tr_closed
noncomputable def c4366 : VerifiedNonhalting4 := ⟨c4366M,
  GhostNGram.check_neverHalts c4366M c4366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4366t_closed)⟩
noncomputable def c4367M : Machine 4 := unpackMachine4 14659188477
noncomputable def c4367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203c43fdc0c8c0c00c0cf03fc0f0c
noncomputable def c4367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c33f0c3030fcb3f2000ccc3
noncomputable def c4367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4367tl c4367tr
noncomputable def c4367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4367t⟩
theorem c4367tl_closed : every (GhostNGram.checkLocal c4367M c4367S 1) c4367tl.values = true := by
  decide +kernel
theorem c4367tr_closed : every (GhostNGram.checkLocal c4367M c4367S 1) c4367tr.values = true := by
  decide +kernel
theorem c4367t_closed : every (GhostNGram.checkLocal c4367M c4367S 1) c4367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4367tl c4367tr (by decide +kernel) c4367tl_closed c4367tr_closed
noncomputable def c4367 : VerifiedNonhalting4 := ⟨c4367M,
  GhostNGram.check_neverHalts c4367M c4367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4367t_closed)⟩
noncomputable def c4368M : Machine 4 := unpackMachine4 14659196477
noncomputable def c4368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10ff4c0c00c0cf03fc0f0c
noncomputable def c4368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c33f0c303c3cb3f2000ccc3
noncomputable def c4368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4368tl c4368tr
noncomputable def c4368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4368t⟩
theorem c4368tl_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368tl.values = true := by
  decide +kernel
theorem c4368tr_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368tr.values = true := by
  decide +kernel
theorem c4368t_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4368tl c4368tr (by decide +kernel) c4368tl_closed c4368tr_closed
noncomputable def c4368 : VerifiedNonhalting4 := ⟨c4368M,
  GhostNGram.check_neverHalts c4368M c4368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4368t_closed)⟩
noncomputable def c4369M : Machine 4 := unpackMachine4 15939044477
noncomputable def c4369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f330fcc30cfccf1f3c7c0c00c0c0c03c7032
noncomputable def c4369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4369t⟩
theorem c4369t_closed : every (GhostNGram.checkLocal c4369M c4369S 1) c4369t.values = true := by
  decide +kernel
noncomputable def c4369 : VerifiedNonhalting4 := ⟨c4369M,
  GhostNGram.check_neverHalts c4369M c4369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4369t_closed)⟩
noncomputable def c4370M : Machine 4 := unpackMachine4 17254244477
noncomputable def c4370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8cf2f3c80f100c0c0cf033032
noncomputable def c4370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3f330fcc30cfff3f
noncomputable def c4370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4370tl c4370tr
noncomputable def c4370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4370t⟩
theorem c4370tl_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370tl.values = true := by
  decide +kernel
theorem c4370tr_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370tr.values = true := by
  decide +kernel
theorem c4370t_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4370tl c4370tr (by decide +kernel) c4370tl_closed c4370tr_closed
noncomputable def c4370 : VerifiedNonhalting4 := ⟨c4370M,
  GhostNGram.check_neverHalts c4370M c4370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4370t_closed)⟩
noncomputable def c4371M : Machine 4 := unpackMachine4 21065444477
noncomputable def c4371tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc78ca04002b1f35a15ad0763e7600541d8f9d82ad0763e76000000032812ad6763d13116a800081c0156763d130002800040c000000006000001d8f180000a763d0316b59d8f44c
noncomputable def c4371tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2c03b1f5d68b00ec7d7000a001d88d6b400ecb3e000003b1e5d16a8007643015003b2cf80540000382b5600000e08a8b0007ab12ad6c7cd6856b5b1f35a15a2c001eac4ab400ecb3e
noncomputable def c4371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23003608481) c4371tl c4371tr
noncomputable def c4371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b1e03b00038000), (unpackWindows 11 3 5 0xb458a8b22d55ad655ac055ad682ad002a00028000), c4371t⟩
theorem c4371tl_closed : every (GhostNGram.checkLocal c4371M c4371S 2) c4371tl.values = true := by
  decide +kernel
theorem c4371tr_closed : every (GhostNGram.checkLocal c4371M c4371S 2) c4371tr.values = true := by
  decide +kernel
theorem c4371t_closed : every (GhostNGram.checkLocal c4371M c4371S 2) c4371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23003608481) c4371tl c4371tr (by decide +kernel) c4371tl_closed c4371tr_closed
noncomputable def c4371 : VerifiedNonhalting4 := ⟨c4371M,
  GhostNGram.check_neverHalts c4371M c4371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4371t_closed)⟩
noncomputable def c4372M : Machine 4 := unpackMachine4 21068644477
noncomputable def c4372tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430cc0f330300c000c000f0033c03c0c
noncomputable def c4372tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc8c332c3cc8cc32c00c8c032c30cb0332
noncomputable def c4372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c4372tll c4372tlr
noncomputable def c4372trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cc30e33c38c00ec33cb03f2c3fc8cc0e
noncomputable def c4372trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccfc3030fc3cc33030c30c33330cc3c3
noncomputable def c4372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c4372trl c4372trr
noncomputable def c4372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c4372tl c4372tr
noncomputable def c4372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c4372t⟩
theorem c4372tll_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372tll.values = true := by
  decide +kernel
theorem c4372tlr_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372tlr.values = true := by
  decide +kernel
theorem c4372tl_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c4372tll c4372tlr (by decide +kernel) c4372tll_closed c4372tlr_closed
theorem c4372trl_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372trl.values = true := by
  decide +kernel
theorem c4372trr_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372trr.values = true := by
  decide +kernel
theorem c4372tr_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c4372trl c4372trr (by decide +kernel) c4372trl_closed c4372trr_closed
theorem c4372t_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c4372tl c4372tr (by decide +kernel) c4372tl_closed c4372tr_closed
noncomputable def c4372 : VerifiedNonhalting4 := ⟨c4372M,
  GhostNGram.check_neverHalts c4372M c4372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4372t_closed)⟩
noncomputable def c4373M : Machine 4 := unpackMachine4 21071844477
noncomputable def c4373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30038cc0e330c803f1300c8c3320f3303c0c0c3300cf0000c000f00c03000f1
noncomputable def c4373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc033fc330f00c30c30c3cc3c0c0ccc030f00c3003c000cc003c300cc303
noncomputable def c4373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c4373tl c4373tr
noncomputable def c4373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c4373t⟩
theorem c4373tl_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373tl.values = true := by
  decide +kernel
theorem c4373tr_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373tr.values = true := by
  decide +kernel
theorem c4373t_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c4373tl c4373tr (by decide +kernel) c4373tl_closed c4373tr_closed
noncomputable def c4373 : VerifiedNonhalting4 := ⟨c4373M,
  GhostNGram.check_neverHalts c4373M c4373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4373t_closed)⟩
noncomputable def c4374M : Machine 4 := unpackMachine4 21084644477
noncomputable def c4374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8fcc03c43f13030f0c00c00f00fc0ccc
noncomputable def c4374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03ff3ce330cfc3c03b30e3ccb0f2cfcb0ce
noncomputable def c4374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4374tl c4374tr
noncomputable def c4374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4374t⟩
theorem c4374tl_closed : every (GhostNGram.checkLocal c4374M c4374S 1) c4374tl.values = true := by
  decide +kernel
theorem c4374tr_closed : every (GhostNGram.checkLocal c4374M c4374S 1) c4374tr.values = true := by
  decide +kernel
theorem c4374t_closed : every (GhostNGram.checkLocal c4374M c4374S 1) c4374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4374tl c4374tr (by decide +kernel) c4374tl_closed c4374tr_closed
noncomputable def c4374 : VerifiedNonhalting4 := ⟨c4374M,
  GhostNGram.check_neverHalts c4374M c4374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4374t_closed)⟩
noncomputable def c4375M : Machine 4 := unpackMachine4 21087844477
noncomputable def c4375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3c80f10fc70323c30ccc00c00f03030fcc
noncomputable def c4375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc33f0c03fcf38c03c03b30ec338f03
noncomputable def c4375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4375tl c4375tr
noncomputable def c4375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4375t⟩
theorem c4375tl_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375tl.values = true := by
  decide +kernel
theorem c4375tr_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375tr.values = true := by
  decide +kernel
theorem c4375t_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4375tl c4375tr (by decide +kernel) c4375tl_closed c4375tr_closed
noncomputable def c4375 : VerifiedNonhalting4 := ⟨c4375M,
  GhostNGram.check_neverHalts c4375M c4375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4375t_closed)⟩
noncomputable def c4376M : Machine 4 := unpackMachine4 21097444477
noncomputable def c4376tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2a001e6a510a80079a90000000ca051081d4d8548420753615000029a328101507536151159800071c85660001c70002800040c000000006000001d4d180000a7535030a881d4d854
noncomputable def c4376tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x110a80ea6cf842a03a9b3e159800753b000a001d48d159800753b2a2a03a9b3d10800eaab6842003aaad805400eaab601500000e0ab3700003822a2003aaad800000ea697
noncomputable def c4376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2270561335721) c4376tl c4376tr
noncomputable def c4376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a9a03a80038000), (unpackWindows 11 3 5 0x1085510a951585668ace10822102a2002a00028000), c4376t⟩
theorem c4376tl_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376tl.values = true := by
  decide +kernel
theorem c4376tr_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376tr.values = true := by
  decide +kernel
theorem c4376t_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2270561335721) c4376tl c4376tr (by decide +kernel) c4376tl_closed c4376tr_closed
noncomputable def c4376 : VerifiedNonhalting4 := ⟨c4376M,
  GhostNGram.check_neverHalts c4376M c4376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4376t_closed)⟩
noncomputable def c4377M : Machine 4 := unpackMachine4 21113444477
noncomputable def c4377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333f0c0333c0c00c00f03030f0c
noncomputable def c4377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc43f13fc4cf13f33fcc03c7cf1
noncomputable def c4377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4377tll c4377tlr
noncomputable def c4377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcfc3330fcc3ff0f0fe0cfb33e00fb332c3cb3f2c0fb3fe
noncomputable def c4377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4377tl c4377tr
noncomputable def c4377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4377t⟩
theorem c4377tll_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377tll.values = true := by
  decide +kernel
theorem c4377tlr_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377tlr.values = true := by
  decide +kernel
theorem c4377tl_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4377tll c4377tlr (by decide +kernel) c4377tll_closed c4377tlr_closed
theorem c4377tr_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377tr.values = true := by
  decide +kernel
theorem c4377t_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4377tl c4377tr (by decide +kernel) c4377tl_closed c4377tr_closed
noncomputable def c4377 : VerifiedNonhalting4 := ⟨c4377M,
  GhostNGram.check_neverHalts c4377M c4377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4377t_closed)⟩
noncomputable def c4378M : Machine 4 := unpackMachine4 21116644477
noncomputable def c4378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc8fcc03c43f13030f0c00c00f00fc0ccc
noncomputable def c4378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0fff3fe330cfc3c0fb33e33cb3f23fcb0fe
noncomputable def c4378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4378tl c4378tr
noncomputable def c4378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4378t⟩
theorem c4378tl_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378tl.values = true := by
  decide +kernel
theorem c4378tr_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378tr.values = true := by
  decide +kernel
theorem c4378t_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4378tl c4378tr (by decide +kernel) c4378tl_closed c4378tr_closed
noncomputable def c4378 : VerifiedNonhalting4 := ⟨c4378M,
  GhostNGram.check_neverHalts c4378M c4378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4378t_closed)⟩
noncomputable def c4379M : Machine 4 := unpackMachine4 21119844477
noncomputable def c4379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323f300f10fc4f0c00c00f03030ccc
noncomputable def c4379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcff8cc33f0f33ec3cb3f2c0fb0fe
noncomputable def c4379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4379tl c4379tr
noncomputable def c4379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4379t⟩
theorem c4379tl_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379tl.values = true := by
  decide +kernel
theorem c4379tr_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379tr.values = true := by
  decide +kernel
theorem c4379t_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4379tl c4379tr (by decide +kernel) c4379tl_closed c4379tr_closed
noncomputable def c4379 : VerifiedNonhalting4 := ⟨c4379M,
  GhostNGram.check_neverHalts c4379M c4379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4379t_closed)⟩
noncomputable def c4380M : Machine 4 := unpackMachine4 22339044477
noncomputable def c4380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30cff0f2cfc8cc303c703200c0c0c3c33332
noncomputable def c4380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4380t⟩
theorem c4380t_closed : every (GhostNGram.checkLocal c4380M c4380S 1) c4380t.values = true := by
  decide +kernel
noncomputable def c4380 : VerifiedNonhalting4 := ⟨c4380M,
  GhostNGram.check_neverHalts c4380M c4380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4380t_closed)⟩
noncomputable def c4381M : Machine 4 := unpackMachine4 23619044477
noncomputable def c4381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0f0cfc30c0f3f2000ccc303cb032ccc8f0c00c0c0c03c70f2
noncomputable def c4381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4381t⟩
theorem c4381t_closed : every (GhostNGram.checkLocal c4381M c4381S 1) c4381t.values = true := by
  decide +kernel
noncomputable def c4381 : VerifiedNonhalting4 := ⟨c4381M,
  GhostNGram.check_neverHalts c4381M c4381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4381t_closed)⟩
noncomputable def c4382M : Machine 4 := unpackMachine4 783908477
noncomputable def c4382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c4c0df034c3100c3c3030300f1
noncomputable def c4382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf300cf03303cc30e003b00e303b30e
noncomputable def c4382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4382tl c4382tr
noncomputable def c4382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4382t⟩
theorem c4382tl_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382tl.values = true := by
  decide +kernel
theorem c4382tr_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382tr.values = true := by
  decide +kernel
theorem c4382t_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4382tl c4382tr (by decide +kernel) c4382tl_closed c4382tr_closed
noncomputable def c4382 : VerifiedNonhalting4 := ⟨c4382M,
  GhostNGram.check_neverHalts c4382M c4382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4382t_closed)⟩
noncomputable def c4383M : Machine 4 := unpackMachine4 790308477
noncomputable def c4383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf3c0c800e3038c0df034c0c00c000c03c4032
noncomputable def c4383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4383t⟩
theorem c4383t_closed : every (GhostNGram.checkLocal c4383M c4383S 1) c4383t.values = true := by
  decide +kernel
noncomputable def c4383 : VerifiedNonhalting4 := ⟨c4383M,
  GhostNGram.check_neverHalts c4383M c4383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4383t_closed)⟩
noncomputable def c4384M : Machine 4 := unpackMachine4 793508477
noncomputable def c4384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d0034c0df034f0c00c4f3000c0c3030300f1
noncomputable def c4384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33038f0e03cf332c3cb032f3340320cc800e
noncomputable def c4384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4384tl c4384tr
noncomputable def c4384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4384t⟩
theorem c4384tl_closed : every (GhostNGram.checkLocal c4384M c4384S 1) c4384tl.values = true := by
  decide +kernel
theorem c4384tr_closed : every (GhostNGram.checkLocal c4384M c4384S 1) c4384tr.values = true := by
  decide +kernel
theorem c4384t_closed : every (GhostNGram.checkLocal c4384M c4384S 1) c4384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4384tl c4384tr (by decide +kernel) c4384tl_closed c4384tr_closed
noncomputable def c4384 : VerifiedNonhalting4 := ⟨c4384M,
  GhostNGram.check_neverHalts c4384M c4384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4384t_closed)⟩
noncomputable def c4385M : Machine 4 := unpackMachine4 796708477
noncomputable def c4385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333cf0320038c0e3037c0d00c0c0c03c4032
noncomputable def c4385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4385t⟩
theorem c4385t_closed : every (GhostNGram.checkLocal c4385M c4385S 1) c4385t.values = true := by
  decide +kernel
noncomputable def c4385 : VerifiedNonhalting4 := ⟨c4385M,
  GhostNGram.check_neverHalts c4385M c4385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4385t_closed)⟩
noncomputable def c4386M : Machine 4 := unpackMachine4 806308477
noncomputable def c4386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c4386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334f0dfc34c0d3030f0c03c7c0d
noncomputable def c4386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c4386tll c4386tlr
noncomputable def c4386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0f333cc33e00f8c3e3cfb0f20ccb332ff37ccd0f34fcdc0cb3f2
noncomputable def c4386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4386tl c4386tr
noncomputable def c4386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4386t⟩
theorem c4386tll_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tll.values = true := by
  decide +kernel
theorem c4386tlr_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tlr.values = true := by
  decide +kernel
theorem c4386tl_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c4386tll c4386tlr (by decide +kernel) c4386tll_closed c4386tlr_closed
theorem c4386tr_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386tr.values = true := by
  decide +kernel
theorem c4386t_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4386tl c4386tr (by decide +kernel) c4386tl_closed c4386tr_closed
noncomputable def c4386 : VerifiedNonhalting4 := ⟨c4386M,
  GhostNGram.check_neverHalts c4386M c4386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4386t_closed)⟩
noncomputable def c4387M : Machine 4 := unpackMachine4 809508477
noncomputable def c4387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c4cf1f3c7c0c00c3c303033c31
noncomputable def c4387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cfbf3e33cfc3ef33703230f833e
noncomputable def c4387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4387tl c4387tr
noncomputable def c4387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4387t⟩
theorem c4387tl_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387tl.values = true := by
  decide +kernel
theorem c4387tr_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387tr.values = true := by
  decide +kernel
theorem c4387t_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4387tl c4387tr (by decide +kernel) c4387tl_closed c4387tr_closed
noncomputable def c4387 : VerifiedNonhalting4 := ⟨c4387M,
  GhostNGram.check_neverHalts c4387M c4387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4387t_closed)⟩
noncomputable def c4388M : Machine 4 := unpackMachine4 815908477
noncomputable def c4388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030300f1
noncomputable def c4388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c4388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4388tl c4388tr
noncomputable def c4388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4388t⟩
theorem c4388tl_closed : every (GhostNGram.checkLocal c4388M c4388S 1) c4388tl.values = true := by
  decide +kernel
theorem c4388tr_closed : every (GhostNGram.checkLocal c4388M c4388S 1) c4388tr.values = true := by
  decide +kernel
theorem c4388t_closed : every (GhostNGram.checkLocal c4388M c4388S 1) c4388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4388tl c4388tr (by decide +kernel) c4388tl_closed c4388tr_closed
noncomputable def c4388 : VerifiedNonhalting4 := ⟨c4388M,
  GhostNGram.check_neverHalts c4388M c4388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4388t_closed)⟩
noncomputable def c4389M : Machine 4 := unpackMachine4 822308477
noncomputable def c4389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330f0c0330ff000c00f033c0c0c
noncomputable def c4389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf37f0df337c0d03c43f13034f0d
noncomputable def c4389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4389tll c4389tlr
noncomputable def c4389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0f333cf0feccf8f3ecff8c3e00fb03ec3cb0320ccb332cfc833e
noncomputable def c4389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4389tl c4389tr
noncomputable def c4389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4389t⟩
theorem c4389tll_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389tll.values = true := by
  decide +kernel
theorem c4389tlr_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389tlr.values = true := by
  decide +kernel
theorem c4389tl_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4389tll c4389tlr (by decide +kernel) c4389tll_closed c4389tlr_closed
theorem c4389tr_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389tr.values = true := by
  decide +kernel
theorem c4389t_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4389tl c4389tr (by decide +kernel) c4389tl_closed c4389tr_closed
noncomputable def c4389 : VerifiedNonhalting4 := ⟨c4389M,
  GhostNGram.check_neverHalts c4389M c4389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4389t_closed)⟩
noncomputable def c4390M : Machine 4 := unpackMachine4 825508477
noncomputable def c4390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334f0dfc340cd03c4c0d00c0c0c3c33c0d
noncomputable def c4390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33cf80f333cc03e0ccb332c3c8c3e
noncomputable def c4390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4390tl c4390tr
noncomputable def c4390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4390t⟩
theorem c4390tl_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390tl.values = true := by
  decide +kernel
theorem c4390tr_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390tr.values = true := by
  decide +kernel
theorem c4390t_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4390tl c4390tr (by decide +kernel) c4390tl_closed c4390tr_closed
noncomputable def c4390 : VerifiedNonhalting4 := ⟨c4390M,
  GhostNGram.check_neverHalts c4390M c4390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4390t_closed)⟩
noncomputable def c4391M : Machine 4 := unpackMachine4 828708477
noncomputable def c4391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcdc0c8ccdf334fcd03c7c0d00c0c0c3c33f0d
noncomputable def c4391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fccf3e03f8cf3cfc8c3e03cb0f20fc833e
noncomputable def c4391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4391tl c4391tr
noncomputable def c4391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4391t⟩
theorem c4391tl_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391tl.values = true := by
  decide +kernel
theorem c4391tr_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391tr.values = true := by
  decide +kernel
theorem c4391t_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4391tl c4391tr (by decide +kernel) c4391tl_closed c4391tr_closed
noncomputable def c4391 : VerifiedNonhalting4 := ⟨c4391M,
  GhostNGram.check_neverHalts c4391M c4391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4391t_closed)⟩
noncomputable def c4392M : Machine 4 := unpackMachine4 3331116477
noncomputable def c4392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0370f133c7cf1f03303100c0c3030300f1
noncomputable def c4392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0fccccf33c3370320ccff33
noncomputable def c4392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4392tl c4392tr
noncomputable def c4392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4392t⟩
theorem c4392tl_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392tl.values = true := by
  decide +kernel
theorem c4392tr_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392tr.values = true := by
  decide +kernel
theorem c4392t_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4392tl c4392tr (by decide +kernel) c4392tl_closed c4392tr_closed
noncomputable def c4392 : VerifiedNonhalting4 := ⟨c4392M,
  GhostNGram.check_neverHalts c4392M c4392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4392t_closed)⟩
noncomputable def c4393M : Machine 4 := unpackMachine4 5891116477
noncomputable def c4393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c4c0df034c3100c3c3030300f1
noncomputable def c4393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fc03cc0f0c3ccf300cf03303cc00f
noncomputable def c4393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4393tl c4393tr
noncomputable def c4393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4393t⟩
theorem c4393tl_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393tl.values = true := by
  decide +kernel
theorem c4393tr_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393tr.values = true := by
  decide +kernel
theorem c4393t_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4393tl c4393tr (by decide +kernel) c4393tl_closed c4393tr_closed
noncomputable def c4393 : VerifiedNonhalting4 := ⟨c4393M,
  GhostNGram.check_neverHalts c4393M c4393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4393t_closed)⟩
noncomputable def c4394M : Machine 4 := unpackMachine4 8451116477
noncomputable def c4394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0fc0c80f333ccc0df034c0c00c000c03c4032
noncomputable def c4394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4394t⟩
theorem c4394t_closed : every (GhostNGram.checkLocal c4394M c4394S 1) c4394t.values = true := by
  decide +kernel
noncomputable def c4394 : VerifiedNonhalting4 := ⟨c4394M,
  GhostNGram.check_neverHalts c4394M c4394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4394t_closed)⟩
noncomputable def c4395M : Machine 4 := unpackMachine4 9731116477
noncomputable def c4395tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc430313f030f00c0f030f30c3ccc0fc300ccc0f030000c030300f0c0300c
noncomputable def c4395tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30dfcc34fc0dfc0343c0dff034000d0c03430f10f0c400f10f3c4f00d
noncomputable def c4395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c4395tll c4395tlr
noncomputable def c4395trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f2f33c8c332330cbcc32f0ccbfccd300c80ccd0c337f0cd0f337c032
noncomputable def c4395trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3cc3c3c0f0c03cf00f3f03cfcf33cfccf0f300ccc30f30f3cc000f
noncomputable def c4395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c4395trl c4395trr
noncomputable def c4395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c4395tl c4395tr
noncomputable def c4395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c4395t⟩
theorem c4395tll_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395tll.values = true := by
  decide +kernel
theorem c4395tlr_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395tlr.values = true := by
  decide +kernel
theorem c4395tl_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c4395tll c4395tlr (by decide +kernel) c4395tll_closed c4395tlr_closed
theorem c4395trl_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395trl.values = true := by
  decide +kernel
theorem c4395trr_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395trr.values = true := by
  decide +kernel
theorem c4395tr_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c4395trl c4395trr (by decide +kernel) c4395trl_closed c4395trr_closed
theorem c4395t_closed : every (GhostNGram.checkLocal c4395M c4395S 2) c4395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c4395tl c4395tr (by decide +kernel) c4395tl_closed c4395tr_closed
noncomputable def c4395 : VerifiedNonhalting4 := ⟨c4395M,
  GhostNGram.check_neverHalts c4395M c4395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4395t_closed)⟩
noncomputable def c4396M : Machine 4 := unpackMachine4 12291116477
noncomputable def c4396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d33340f130c4f31f037ff03033f3000c3c30f3c0f0c
noncomputable def c4396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3c3c00f33ccff3303f0f2cfcb0323f37fcdccc8033
noncomputable def c4396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4396tl c4396tr
noncomputable def c4396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4396t⟩
theorem c4396tl_closed : every (GhostNGram.checkLocal c4396M c4396S 1) c4396tl.values = true := by
  decide +kernel
theorem c4396tr_closed : every (GhostNGram.checkLocal c4396M c4396S 1) c4396tr.values = true := by
  decide +kernel
theorem c4396t_closed : every (GhostNGram.checkLocal c4396M c4396S 1) c4396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4396tl c4396tr (by decide +kernel) c4396tl_closed c4396tr_closed
noncomputable def c4396 : VerifiedNonhalting4 := ⟨c4396M,
  GhostNGram.check_neverHalts c4396M c4396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4396t_closed)⟩
noncomputable def c4397M : Machine 4 := unpackMachine4 16131116477
noncomputable def c4397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c4cf1f3c7c0c00c3c303033c31
noncomputable def c4397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcf3f33703233ccc3f
noncomputable def c4397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4397tl c4397tr
noncomputable def c4397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4397t⟩
theorem c4397tl_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397tl.values = true := by
  decide +kernel
theorem c4397tr_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397tr.values = true := by
  decide +kernel
theorem c4397t_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4397tl c4397tr (by decide +kernel) c4397tl_closed c4397tr_closed
noncomputable def c4397 : VerifiedNonhalting4 := ⟨c4397M,
  GhostNGram.check_neverHalts c4397M c4397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4397t_closed)⟩
noncomputable def c4398M : Machine 4 := unpackMachine4 18691116477
noncomputable def c4398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030300f1
noncomputable def c4398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c4398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4398tl c4398tr
noncomputable def c4398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4398t⟩
theorem c4398tl_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398tl.values = true := by
  decide +kernel
theorem c4398tr_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398tr.values = true := by
  decide +kernel
theorem c4398t_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4398tl c4398tr (by decide +kernel) c4398tl_closed c4398tr_closed
noncomputable def c4398 : VerifiedNonhalting4 := ⟨c4398M,
  GhostNGram.check_neverHalts c4398M c4398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4398t_closed)⟩
noncomputable def c4399M : Machine 4 := unpackMachine4 22531116477
noncomputable def c4399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf037f0d0337f0c03c7c0c00c0c0c3c30cf1
noncomputable def c4399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cffcf33fcc333cccb0f233cfff3
noncomputable def c4399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4399tl c4399tr
noncomputable def c4399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4399t⟩
theorem c4399tl_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tl.values = true := by
  decide +kernel
theorem c4399tr_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tr.values = true := by
  decide +kernel
theorem c4399t_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4399tl c4399tr (by decide +kernel) c4399tl_closed c4399tr_closed
noncomputable def c4399 : VerifiedNonhalting4 := ⟨c4399M,
  GhostNGram.check_neverHalts c4399M c4399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4399t_closed)⟩
noncomputable def c4400M : Machine 4 := unpackMachine4 25091156477
noncomputable def c4400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8cfdf3f4ffdf0c40f100c3c303033c3d
noncomputable def c4400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33cfcf30fcccff
noncomputable def c4400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4400tl c4400tr
noncomputable def c4400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4400t⟩
theorem c4400tl_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400tl.values = true := by
  decide +kernel
theorem c4400tr_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400tr.values = true := by
  decide +kernel
theorem c4400t_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4400tl c4400tr (by decide +kernel) c4400tl_closed c4400tr_closed
noncomputable def c4400 : VerifiedNonhalting4 := ⟨c4400M,
  GhostNGram.check_neverHalts c4400M c4400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4400t_closed)⟩
noncomputable def c4401M : Machine 4 := unpackMachine4 790388477
noncomputable def c4401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdfcf4cfdf3f4f0c03c4c0c00c03300c33c3d
noncomputable def c4401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc3ce3f38cf30fcb3f2ccc80f2c3c8cce
noncomputable def c4401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4401tl c4401tr
noncomputable def c4401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4401t⟩
theorem c4401tl_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tl.values = true := by
  decide +kernel
theorem c4401tr_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tr.values = true := by
  decide +kernel
theorem c4401t_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4401tl c4401tr (by decide +kernel) c4401tl_closed c4401tr_closed
noncomputable def c4401 : VerifiedNonhalting4 := ⟨c4401M,
  GhostNGram.check_neverHalts c4401M c4401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4401t_closed)⟩
noncomputable def c4402M : Machine 4 := unpackMachine4 793588477
noncomputable def c4402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7f3df0f433d33f4f0c0cc4ff000c0cf030300f1
noncomputable def c4402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fccfce33383ce33cf0f20fcb332fff703203cb3f2
noncomputable def c4402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4402tl c4402tr
noncomputable def c4402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4402t⟩
theorem c4402tl_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402tl.values = true := by
  decide +kernel
theorem c4402tr_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402tr.values = true := by
  decide +kernel
theorem c4402t_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4402tl c4402tr (by decide +kernel) c4402tl_closed c4402tr_closed
noncomputable def c4402 : VerifiedNonhalting4 := ⟨c4402M,
  GhostNGram.check_neverHalts c4402M c4402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4402t_closed)⟩
noncomputable def c4403M : Machine 4 := unpackMachine4 796788477
noncomputable def c4403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd00c8f3dfcf7cfd03c4c3d00c0c0c3c33c3d
noncomputable def c4403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcccce3f380f3cfc830e0ccb332c3c80ce
noncomputable def c4403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4403tl c4403tr
noncomputable def c4403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4403t⟩
theorem c4403tl_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403tl.values = true := by
  decide +kernel
theorem c4403tr_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403tr.values = true := by
  decide +kernel
theorem c4403t_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4403tl c4403tr (by decide +kernel) c4403tl_closed c4403tr_closed
noncomputable def c4403 : VerifiedNonhalting4 := ⟨c4403M,
  GhostNGram.check_neverHalts c4403M c4403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4403t_closed)⟩
noncomputable def c4404M : Machine 4 := unpackMachine4 822388477
noncomputable def c4404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd3f300f10fc4c0c33303f000c0cf03fc03cc
noncomputable def c4404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fcccfe0ffb3fec0f80fe3ff70320fcb0fe
noncomputable def c4404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4404tl c4404tr
noncomputable def c4404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4404t⟩
theorem c4404tl_closed : every (GhostNGram.checkLocal c4404M c4404S 1) c4404tl.values = true := by
  decide +kernel
theorem c4404tr_closed : every (GhostNGram.checkLocal c4404M c4404S 1) c4404tr.values = true := by
  decide +kernel
theorem c4404t_closed : every (GhostNGram.checkLocal c4404M c4404S 1) c4404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4404tl c4404tr (by decide +kernel) c4404tl_closed c4404tr_closed
noncomputable def c4404 : VerifiedNonhalting4 := ⟨c4404M,
  GhostNGram.check_neverHalts c4404M c4404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4404t_closed)⟩
noncomputable def c4405M : Machine 4 := unpackMachine4 825588477
noncomputable def c4405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdffc7c3d0fc4cf1f3c4ff1ff33ccc3f33c0c00c0c0c33300f1
noncomputable def c4405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333cfcf33ff83fecffbffe33fb03ec3fb0323ff7ffd0fcbcfe
noncomputable def c4405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4405tl c4405tr
noncomputable def c4405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4405t⟩
theorem c4405tl_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tl.values = true := by
  decide +kernel
theorem c4405tr_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tr.values = true := by
  decide +kernel
theorem c4405t_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4405tl c4405tr (by decide +kernel) c4405tl_closed c4405tr_closed
noncomputable def c4405 : VerifiedNonhalting4 := ⟨c4405M,
  GhostNGram.check_neverHalts c4405M c4405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4405t_closed)⟩
noncomputable def c4406M : Machine 4 := unpackMachine4 828788477
noncomputable def c4406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f30fc8cfe0ff8cfd3ff40f100c0c0cf0f7032
noncomputable def c4406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4406t⟩
theorem c4406t_closed : every (GhostNGram.checkLocal c4406M c4406S 1) c4406t.values = true := by
  decide +kernel
noncomputable def c4406 : VerifiedNonhalting4 := ⟨c4406M,
  GhostNGram.check_neverHalts c4406M c4406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4406t_closed)⟩
noncomputable def c4407M : Machine 4 := unpackMachine4 5891196477
noncomputable def c4407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70f1f0f4c3100c3c3030300f1
noncomputable def c4407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cccf0f3f00f00cccf3003c0cf
noncomputable def c4407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4407tl c4407tr
noncomputable def c4407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4407t⟩
theorem c4407tl_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tl.values = true := by
  decide +kernel
theorem c4407tr_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tr.values = true := by
  decide +kernel
theorem c4407t_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4407tl c4407tr (by decide +kernel) c4407tl_closed c4407tr_closed
noncomputable def c4407 : VerifiedNonhalting4 := ⟨c4407M,
  GhostNGram.check_neverHalts c4407M c4407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4407t_closed)⟩
noncomputable def c4408M : Machine 4 := unpackMachine4 8451196477
noncomputable def c4408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdfcf4cfdf3f4f0c03c4c0c00c03300c33c3d
noncomputable def c4408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f33fccccf0fcb3f2ccc80f2c3c8cf3
noncomputable def c4408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4408tl c4408tr
noncomputable def c4408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4408t⟩
theorem c4408tl_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408tl.values = true := by
  decide +kernel
theorem c4408tr_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408tr.values = true := by
  decide +kernel
theorem c4408t_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4408tl c4408tr (by decide +kernel) c4408tl_closed c4408tr_closed
noncomputable def c4408 : VerifiedNonhalting4 := ⟨c4408M,
  GhostNGram.check_neverHalts c4408M c4408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4408t_closed)⟩
noncomputable def c4409M : Machine 4 := unpackMachine4 18691196477
noncomputable def c4409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f7c3100c3c3030300f1
noncomputable def c4409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33cfcf3f0ffcff
noncomputable def c4409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4409tl c4409tr
noncomputable def c4409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4409t⟩
theorem c4409tl_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409tl.values = true := by
  decide +kernel
theorem c4409tr_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409tr.values = true := by
  decide +kernel
theorem c4409t_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4409tl c4409tr (by decide +kernel) c4409tl_closed c4409tr_closed
noncomputable def c4409 : VerifiedNonhalting4 := ⟨c4409M,
  GhostNGram.check_neverHalts c4409M c4409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4409t_closed)⟩
noncomputable def c4410M : Machine 4 := unpackMachine4 841596477
noncomputable def c4410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030300f1
noncomputable def c4410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3f038ccef33bcf3
noncomputable def c4410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4410tl c4410tr
noncomputable def c4410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4410t⟩
theorem c4410tl_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410tl.values = true := by
  decide +kernel
theorem c4410tr_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410tr.values = true := by
  decide +kernel
theorem c4410t_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4410tl c4410tr (by decide +kernel) c4410tl_closed c4410tr_closed
noncomputable def c4410 : VerifiedNonhalting4 := ⟨c4410M,
  GhostNGram.check_neverHalts c4410M c4410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4410t_closed)⟩
noncomputable def c4411M : Machine 4 := unpackMachine4 22607844477
noncomputable def c4411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1f3300f100c0c0c33330f1
noncomputable def c4411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff33cfcf303fc03330cb00ef03b033
noncomputable def c4411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4411tl c4411tr
noncomputable def c4411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4411t⟩
theorem c4411tl_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411tl.values = true := by
  decide +kernel
theorem c4411tr_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411tr.values = true := by
  decide +kernel
theorem c4411t_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4411tl c4411tr (by decide +kernel) c4411tl_closed c4411tr_closed
noncomputable def c4411 : VerifiedNonhalting4 := ⟨c4411M,
  GhostNGram.check_neverHalts c4411M c4411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4411t_closed)⟩
noncomputable def c4412M : Machine 4 := unpackMachine4 857508477
noncomputable def c4412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3340320034c0d3c34f0c00c4f3000c0c3030300f1
noncomputable def c4412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fc3bcce03ccc0ef03b0f20ccb3320038f0e
noncomputable def c4412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4412tl c4412tr
noncomputable def c4412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4412t⟩
theorem c4412tl_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tl.values = true := by
  decide +kernel
theorem c4412tr_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tr.values = true := by
  decide +kernel
theorem c4412t_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4412tl c4412tr (by decide +kernel) c4412tl_closed c4412tr_closed
noncomputable def c4412 : VerifiedNonhalting4 := ⟨c4412M,
  GhostNGram.check_neverHalts c4412M c4412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4412t_closed)⟩
noncomputable def c4413M : Machine 4 := unpackMachine4 857588477
noncomputable def c4413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3032ccc8f3d30f433d0ff4f0c0cc4ff000c0cf030300f1
noncomputable def c4413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcffcef338fce33cff0e033b3f2c3c83f2f038cce
noncomputable def c4413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4413tl c4413tr
noncomputable def c4413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4413t⟩
theorem c4413tl_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tl.values = true := by
  decide +kernel
theorem c4413tr_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tr.values = true := by
  decide +kernel
theorem c4413t_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4413tl c4413tr (by decide +kernel) c4413tl_closed c4413tr_closed
noncomputable def c4413 : VerifiedNonhalting4 := ⟨c4413M,
  GhostNGram.check_neverHalts c4413M c4413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4413t_closed)⟩
noncomputable def c4414M : Machine 4 := unpackMachine4 860644477
noncomputable def c4414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc0ef0380f300cb03200c0c0c03c400e
noncomputable def c4414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4414t⟩
theorem c4414t_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414t.values = true := by
  decide +kernel
noncomputable def c4414 : VerifiedNonhalting4 := ⟨c4414M,
  GhostNGram.check_neverHalts c4414M c4414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4414t_closed)⟩
noncomputable def c4415M : Machine 4 := unpackMachine4 8543844477
noncomputable def c4415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0380f333cc032c0c8c0c00c000c03c4c0e
noncomputable def c4415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4415t⟩
theorem c4415t_closed : every (GhostNGram.checkLocal c4415M c4415S 1) c4415t.values = true := by
  decide +kernel
noncomputable def c4415 : VerifiedNonhalting4 := ⟨c4415M,
  GhostNGram.check_neverHalts c4415M c4415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4415t_closed)⟩
noncomputable def c4416M : Machine 4 := unpackMachine4 21343844477
noncomputable def c4416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbcf23fcbc32c0c8c3233c80f10f30fcc03300300fc0c0c33303f1
noncomputable def c4416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3f3ccccf303fcc33cf38033c33b00ef0380ce0f38333
noncomputable def c4416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4416tl c4416tr
noncomputable def c4416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4416t⟩
theorem c4416tl_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tl.values = true := by
  decide +kernel
theorem c4416tr_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tr.values = true := by
  decide +kernel
theorem c4416t_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4416tl c4416tr (by decide +kernel) c4416tl_closed c4416tr_closed
noncomputable def c4416 : VerifiedNonhalting4 := ⟨c4416M,
  GhostNGram.check_neverHalts c4416M c4416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4416t_closed)⟩
noncomputable def c4417M : Machine 4 := unpackMachine4 870308477
noncomputable def c4417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334fff00c03000f10cfc0f3f0000c3f0303c3c03ff0
noncomputable def c4417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc0f3e0fcf830f303cc8f03e03f343fcd300c8333e
noncomputable def c4417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c4417tl c4417tr
noncomputable def c4417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c4417t⟩
theorem c4417tl_closed : every (GhostNGram.checkLocal c4417M c4417S 2) c4417tl.values = true := by
  decide +kernel
theorem c4417tr_closed : every (GhostNGram.checkLocal c4417M c4417S 2) c4417tr.values = true := by
  decide +kernel
theorem c4417t_closed : every (GhostNGram.checkLocal c4417M c4417S 2) c4417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c4417tl c4417tr (by decide +kernel) c4417tl_closed c4417tr_closed
noncomputable def c4417 : VerifiedNonhalting4 := ⟨c4417M,
  GhostNGram.check_neverHalts c4417M c4417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4417t_closed)⟩
noncomputable def c4418M : Machine 4 := unpackMachine4 873508477
noncomputable def c4418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c0c00c3c303033c31
noncomputable def c4418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3e33cc33ef337032f0f8f3e
noncomputable def c4418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4418tl c4418tr
noncomputable def c4418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4418t⟩
theorem c4418tl_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tl.values = true := by
  decide +kernel
theorem c4418tr_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tr.values = true := by
  decide +kernel
theorem c4418t_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4418tl c4418tr (by decide +kernel) c4418tl_closed c4418tr_closed
noncomputable def c4418 : VerifiedNonhalting4 := ⟨c4418M,
  GhostNGram.check_neverHalts c4418M c4418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4418t_closed)⟩
noncomputable def c4419M : Machine 4 := unpackMachine4 873588477
noncomputable def c4419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ffbc3e0ffbffef3f40f133f4c0c00c3c30f0c7032
noncomputable def c4419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4419t⟩
theorem c4419t_closed : every (GhostNGram.checkLocal c4419M c4419S 1) c4419t.values = true := by
  decide +kernel
noncomputable def c4419 : VerifiedNonhalting4 := ⟨c4419M,
  GhostNGram.check_neverHalts c4419M c4419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4419t_closed)⟩
noncomputable def c4420M : Machine 4 := unpackMachine4 8556644477
noncomputable def c4420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb032f0c80f23c33f0c00c0c0c0c300f1
noncomputable def c4420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333fcf333fbcfe33cc3f3
noncomputable def c4420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4420tl c4420tr
noncomputable def c4420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4420t⟩
theorem c4420tl_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420tl.values = true := by
  decide +kernel
theorem c4420tr_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420tr.values = true := by
  decide +kernel
theorem c4420t_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4420tl c4420tr (by decide +kernel) c4420tl_closed c4420tr_closed
noncomputable def c4420 : VerifiedNonhalting4 := ⟨c4420M,
  GhostNGram.check_neverHalts c4420M c4420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4420t_closed)⟩
noncomputable def c4421M : Machine 4 := unpackMachine4 21356644477
noncomputable def c4421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032ff300f1c3c73cc00c0c0c0f30fcc
noncomputable def c4421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ff0fe30fbc3e03f8cf3
noncomputable def c4421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4421tl c4421tr
noncomputable def c4421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4421t⟩
theorem c4421tl_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421tl.values = true := by
  decide +kernel
theorem c4421tr_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421tr.values = true := by
  decide +kernel
theorem c4421t_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4421tl c4421tr (by decide +kernel) c4421tl_closed c4421tr_closed
noncomputable def c4421 : VerifiedNonhalting4 := ⟨c4421M,
  GhostNGram.check_neverHalts c4421M c4421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4421t_closed)⟩
noncomputable def c4422M : Machine 4 := unpackMachine4 8559844477
noncomputable def c4422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80f1c0cbc320c30f0c00c0c0cf033f0c
noncomputable def c4422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffcfc0f33cfcf333fbcfef0cc3f3
noncomputable def c4422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4422tl c4422tr
noncomputable def c4422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4422t⟩
theorem c4422tl_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422tl.values = true := by
  decide +kernel
theorem c4422tr_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422tr.values = true := by
  decide +kernel
theorem c4422t_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4422tl c4422tr (by decide +kernel) c4422tl_closed c4422tr_closed
noncomputable def c4422 : VerifiedNonhalting4 := ⟨c4422M,
  GhostNGram.check_neverHalts c4422M c4422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4422t_closed)⟩
noncomputable def c4423M : Machine 4 := unpackMachine4 21359844477
noncomputable def c4423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1c0c8fccff300f1c3303cc00c0c0c03333cc
noncomputable def c4423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf3f3ccc3fc3f8c3300fbc3e03fbc33
noncomputable def c4423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4423tl c4423tr
noncomputable def c4423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4423t⟩
theorem c4423tl_closed : every (GhostNGram.checkLocal c4423M c4423S 1) c4423tl.values = true := by
  decide +kernel
theorem c4423tr_closed : every (GhostNGram.checkLocal c4423M c4423S 1) c4423tr.values = true := by
  decide +kernel
theorem c4423t_closed : every (GhostNGram.checkLocal c4423M c4423S 1) c4423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4423tl c4423tr (by decide +kernel) c4423tl_closed c4423tr_closed
noncomputable def c4423 : VerifiedNonhalting4 := ⟨c4423M,
  GhostNGram.check_neverHalts c4423M c4423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4423t_closed)⟩
noncomputable def c4424M : Machine 4 := unpackMachine4 886308477
noncomputable def c4424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c8332ccc83cd03c43f1c0c8ccc3c300cc3fc003003c0cf03030fcc
noncomputable def c4424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff303cccf3cffb0fef3fbffe3cf833eccf8c3e00fb03ef0fbf3e
noncomputable def c4424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4424tl c4424tr
noncomputable def c4424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4424t⟩
theorem c4424tl_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424tl.values = true := by
  decide +kernel
theorem c4424tr_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424tr.values = true := by
  decide +kernel
theorem c4424t_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4424tl c4424tr (by decide +kernel) c4424tl_closed c4424tr_closed
noncomputable def c4424 : VerifiedNonhalting4 := ⟨c4424M,
  GhostNGram.check_neverHalts c4424M c4424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4424t_closed)⟩
noncomputable def c4425M : Machine 4 := unpackMachine4 886388477
noncomputable def c4425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10ff43cc3f300f13fc0c0c00c0cf00fc0ccc
noncomputable def c4425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fcc3fecff8ffe03fb0fe0fcb03ef0f8cfe
noncomputable def c4425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4425tl c4425tr
noncomputable def c4425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4425t⟩
theorem c4425tl_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425tl.values = true := by
  decide +kernel
theorem c4425tr_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425tr.values = true := by
  decide +kernel
theorem c4425t_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4425tl c4425tr (by decide +kernel) c4425tl_closed c4425tr_closed
noncomputable def c4425 : VerifiedNonhalting4 := ⟨c4425M,
  GhostNGram.check_neverHalts c4425M c4425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4425t_closed)⟩
noncomputable def c4426M : Machine 4 := unpackMachine4 886396477
noncomputable def c4426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10ff43cc3f300f13fc0c0c00c0cf00fc0ccc
noncomputable def c4426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3fe3ff8cf3c3f8cfec0fbc3e03f83fe
noncomputable def c4426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4426tl c4426tr
noncomputable def c4426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4426t⟩
theorem c4426tl_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426tl.values = true := by
  decide +kernel
theorem c4426tr_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426tr.values = true := by
  decide +kernel
theorem c4426t_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4426tl c4426tr (by decide +kernel) c4426tl_closed c4426tr_closed
noncomputable def c4426 : VerifiedNonhalting4 := ⟨c4426M,
  GhostNGram.check_neverHalts c4426M c4426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4426t_closed)⟩
noncomputable def c4427M : Machine 4 := unpackMachine4 889508477
noncomputable def c4427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8fcdc0c80f100c0c0c3c30ccd
noncomputable def c4427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cff3ecfcbc3e0cfbcfe
noncomputable def c4427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4427tl c4427tr
noncomputable def c4427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4427t⟩
theorem c4427tl_closed : every (GhostNGram.checkLocal c4427M c4427S 1) c4427tl.values = true := by
  decide +kernel
theorem c4427tr_closed : every (GhostNGram.checkLocal c4427M c4427S 1) c4427tr.values = true := by
  decide +kernel
theorem c4427t_closed : every (GhostNGram.checkLocal c4427M c4427S 1) c4427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4427tl c4427tr (by decide +kernel) c4427tl_closed c4427tr_closed
noncomputable def c4427 : VerifiedNonhalting4 := ⟨c4427M,
  GhostNGram.check_neverHalts c4427M c4427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4427t_closed)⟩
noncomputable def c4428M : Machine 4 := unpackMachine4 889588477
noncomputable def c4428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdffc4cfd0fc4cf1f3c4ff1ff33ccc3f33c0c00c0c0c33300f1
noncomputable def c4428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333cfcf33ff83fecffbffec3fb03ef0fb0323ff7ffd0fc8cfe
noncomputable def c4428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4428tl c4428tr
noncomputable def c4428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4428t⟩
theorem c4428tl_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428tl.values = true := by
  decide +kernel
theorem c4428tr_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428tr.values = true := by
  decide +kernel
theorem c4428t_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4428tl c4428tr (by decide +kernel) c4428tl_closed c4428tr_closed
noncomputable def c4428 : VerifiedNonhalting4 := ⟨c4428M,
  GhostNGram.check_neverHalts c4428M c4428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4428t_closed)⟩
noncomputable def c4429M : Machine 4 := unpackMachine4 892644477
noncomputable def c4429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fcccfe0ff8ffec0c83f200c0c0c03c7c3e
noncomputable def c4429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4429t⟩
theorem c4429t_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429t.values = true := by
  decide +kernel
noncomputable def c4429 : VerifiedNonhalting4 := ⟨c4429M,
  GhostNGram.check_neverHalts c4429M c4429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4429t_closed)⟩
noncomputable def c4430M : Machine 4 := unpackMachine4 8575844477
noncomputable def c4430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2ccc80f2c3c8f0c03c4c0c00c03300c33032
noncomputable def c4430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f33fccccf3ffbffefcf8cfef3f8cf3
noncomputable def c4430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4430tl c4430tr
noncomputable def c4430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4430t⟩
theorem c4430tl_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430tl.values = true := by
  decide +kernel
theorem c4430tr_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430tr.values = true := by
  decide +kernel
theorem c4430t_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4430tl c4430tr (by decide +kernel) c4430tl_closed c4430tr_closed
noncomputable def c4430 : VerifiedNonhalting4 := ⟨c4430M,
  GhostNGram.check_neverHalts c4430M c4430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4430t_closed)⟩
noncomputable def c4431M : Machine 4 := unpackMachine4 21375844477
noncomputable def c4431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fe0fc7032c0f83cc3f30c0c00c03f033300f1
noncomputable def c4431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fccff333fcffefff83fe33fbcfecff8cf3
noncomputable def c4431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4431tl c4431tr
noncomputable def c4431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4431t⟩
theorem c4431tl_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431tl.values = true := by
  decide +kernel
theorem c4431tr_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431tr.values = true := by
  decide +kernel
theorem c4431t_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4431tl c4431tr (by decide +kernel) c4431tl_closed c4431tr_closed
noncomputable def c4431 : VerifiedNonhalting4 := ⟨c4431M,
  GhostNGram.check_neverHalts c4431M c4431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4431t_closed)⟩
noncomputable def c4432M : Machine 4 := unpackMachine4 3459092477
noncomputable def c4432tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6c14acd0015b052b3400004336714001aa52b340056a94acd0000a0001030002ab3640c00000000601b4280001800000acd86000002b36714
noncomputable def c4432tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x368a529594002a959b3500010566cd40028e19b3500019b0ca04ada0003815015a01c3340ada00002810000000ca040002959b35
noncomputable def c4432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1759554768) c4432tll c4432tlr
noncomputable def c4432trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d056676805429599da001ca56676805441599da2b6838295940da007056503690529594ada414a565036838295940540000382
noncomputable def c4432trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a386693c056a959a4f001b056693c056c159a4f0000accdaec00043336bb015a000287c00280076a3000aaccda8c006a959a4f
noncomputable def c4432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1893833178) c4432trl c4432trr
noncomputable def c4432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745756992869) c4432tl c4432tr
noncomputable def c4432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x70cc15952b2acd80380e0a8294a5280018000), (unpackWindows 5 3 5 0x15b4015a00340028000), c4432t⟩
theorem c4432tll_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432tll.values = true := by
  decide +kernel
theorem c4432tlr_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432tlr.values = true := by
  decide +kernel
theorem c4432tl_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1759554768) c4432tll c4432tlr (by decide +kernel) c4432tll_closed c4432tlr_closed
theorem c4432trl_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432trl.values = true := by
  decide +kernel
theorem c4432trr_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432trr.values = true := by
  decide +kernel
theorem c4432tr_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1893833178) c4432trl c4432trr (by decide +kernel) c4432trl_closed c4432trr_closed
theorem c4432t_closed : every (GhostNGram.checkLocal c4432M c4432S 2) c4432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745756992869) c4432tl c4432tr (by decide +kernel) c4432tl_closed c4432tr_closed
noncomputable def c4432 : VerifiedNonhalting4 := ⟨c4432M,
  GhostNGram.check_neverHalts c4432M c4432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4432t_closed)⟩
noncomputable def c4433M : Machine 4 := unpackMachine4 3459108477
noncomputable def c4433tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x138a8e6e9d84e2ae9ba76138ace739b84e2a39ce6e138aba739b84e2a01ba76138a80739b84e2a374e6e0002800050c00000000601b8280001804e2a000e6e138acdd39b8
noncomputable def c4433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x27039bab6409c3a6ead90270e9cdd5409c4e73755027001bab6409c0dd37550271374dd54adc00037152b700000a040000003281027001cdd5409c0e73755
noncomputable def c4433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342930610648) c4433tll c4433tlr
noncomputable def c4433trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x48e6eee20012e9bbb880003ad6ec20021375add40550000382015a01bbb8800d3a6eb75003539badd405d006eb750270375ab6409c4dd6ad9003439badd40080dd6b75
noncomputable def c4433trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13375b1dc004bad6c77000a001daac0028dddd370012375b1dc0003add817015a000307c0003add483000a375bba80004dd6eea00016b7520c0004dddd27
noncomputable def c4433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290202850) c4433trl c4433trr
noncomputable def c4433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41958173401) c4433tl c4433tr
noncomputable def c4433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xeb5a6eb0dd69ce6e9cc739cdd31ba601ce7373a6e1cdc01b80018000), (unpackWindows 6 3 5 0xadc0138015a00240028000), c4433t⟩
theorem c4433tll_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433tll.values = true := by
  decide +kernel
theorem c4433tlr_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433tlr.values = true := by
  decide +kernel
theorem c4433tl_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342930610648) c4433tll c4433tlr (by decide +kernel) c4433tll_closed c4433tlr_closed
theorem c4433trl_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433trl.values = true := by
  decide +kernel
theorem c4433trr_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433trr.values = true := by
  decide +kernel
theorem c4433tr_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290202850) c4433trl c4433trr (by decide +kernel) c4433trl_closed c4433trr_closed
theorem c4433t_closed : every (GhostNGram.checkLocal c4433M c4433S 2) c4433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41958173401) c4433tl c4433tr (by decide +kernel) c4433tl_closed c4433tr_closed
noncomputable def c4433 : VerifiedNonhalting4 := ⟨c4433M,
  GhostNGram.check_neverHalts c4433M c4433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4433t_closed)⟩
noncomputable def c4434M : Machine 4 := unpackMachine4 3459116477
noncomputable def c4434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf0cdc3c40cdc0c403030c0c0c03c7032
noncomputable def c4434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4434t⟩
theorem c4434t_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434t.values = true := by
  decide +kernel
noncomputable def c4434 : VerifiedNonhalting4 := ⟨c4434M,
  GhostNGram.check_neverHalts c4434M c4434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4434t_closed)⟩
noncomputable def c4435M : Machine 4 := unpackMachine4 3459188477
noncomputable def c4435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf2cff70fd0ff7032c0f40f1c3c4c0c00c0c30c0c40fd
noncomputable def c4435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33fc0f333c3cf3fcc3f3cfcccf33fcbff2f3cfff3
noncomputable def c4435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4435tl c4435tr
noncomputable def c4435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4435t⟩
theorem c4435tl_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435tl.values = true := by
  decide +kernel
theorem c4435tr_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435tr.values = true := by
  decide +kernel
theorem c4435t_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4435tl c4435tr (by decide +kernel) c4435tl_closed c4435tr_closed
noncomputable def c4435 : VerifiedNonhalting4 := ⟨c4435M,
  GhostNGram.check_neverHalts c4435M c4435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4435t_closed)⟩
noncomputable def c4436M : Machine 4 := unpackMachine4 3459196477
noncomputable def c4436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030300f1
noncomputable def c4436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c4436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4436tl c4436tr
noncomputable def c4436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4436t⟩
theorem c4436tl_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436tl.values = true := by
  decide +kernel
theorem c4436tr_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436tr.values = true := by
  decide +kernel
theorem c4436t_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4436tl c4436tr (by decide +kernel) c4436tl_closed c4436tr_closed
noncomputable def c4436 : VerifiedNonhalting4 := ⟨c4436M,
  GhostNGram.check_neverHalts c4436M c4436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4436t_closed)⟩
noncomputable def c4437M : Machine 4 := unpackMachine4 9859092477
noncomputable def c4437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc0c80f333cc00d3034c0c00c000c03c4032
noncomputable def c4437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4437t⟩
theorem c4437t_closed : every (GhostNGram.checkLocal c4437M c4437S 1) c4437t.values = true := by
  decide +kernel
noncomputable def c4437 : VerifiedNonhalting4 := ⟨c4437M,
  GhostNGram.check_neverHalts c4437M c4437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4437t_closed)⟩
noncomputable def c4438M : Machine 4 := unpackMachine4 11158244477
noncomputable def c4438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30380f333cc032c0c8c0c00c000c03c400e
noncomputable def c4438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4438t⟩
theorem c4438t_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438t.values = true := by
  decide +kernel
noncomputable def c4438 : VerifiedNonhalting4 := ⟨c4438M,
  GhostNGram.check_neverHalts c4438M c4438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4438t_closed)⟩
noncomputable def c4439M : Machine 4 := unpackMachine4 14979092477
noncomputable def c4439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f0c03c4ccdf03030c00c3c303030f0c
noncomputable def c4439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffff3f0fccfff3cc3f303cb0f233ccff3
noncomputable def c4439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4439tl c4439tr
noncomputable def c4439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4439t⟩
theorem c4439tl_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439tl.values = true := by
  decide +kernel
theorem c4439tr_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439tr.values = true := by
  decide +kernel
theorem c4439t_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4439tl c4439tr (by decide +kernel) c4439tl_closed c4439tr_closed
noncomputable def c4439 : VerifiedNonhalting4 := ⟨c4439M,
  GhostNGram.check_neverHalts c4439M c4439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4439t_closed)⟩
noncomputable def c4440M : Machine 4 := unpackMachine4 16259092477
noncomputable def c4440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337f0cf0c40f1f03030c00c3c303030f0c
noncomputable def c4440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcff3ffcfc3f33cfcf3c0c80f2c3c83f3
noncomputable def c4440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4440tl c4440tr
noncomputable def c4440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4440t⟩
theorem c4440tl_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440tl.values = true := by
  decide +kernel
theorem c4440tr_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440tr.values = true := by
  decide +kernel
theorem c4440t_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4440tl c4440tr (by decide +kernel) c4440tl_closed c4440tr_closed
noncomputable def c4440 : VerifiedNonhalting4 := ⟨c4440M,
  GhostNGram.check_neverHalts c4440M c4440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4440t_closed)⟩
noncomputable def c4441M : Machine 4 := unpackMachine4 16259116477
noncomputable def c4441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c0c00c3c303033c31
noncomputable def c4441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcf3f33703233cfc3f
noncomputable def c4441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4441tl c4441tr
noncomputable def c4441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4441t⟩
theorem c4441tl_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441tl.values = true := by
  decide +kernel
theorem c4441tr_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441tr.values = true := by
  decide +kernel
theorem c4441t_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4441tl c4441tr (by decide +kernel) c4441tl_closed c4441tr_closed
noncomputable def c4441 : VerifiedNonhalting4 := ⟨c4441M,
  GhostNGram.check_neverHalts c4441M c4441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4441t_closed)⟩
noncomputable def c4442M : Machine 4 := unpackMachine4 16259196477
noncomputable def c4442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccf3f3cc3fff3f40f133f4c0c00c3c30f0c7032
noncomputable def c4442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4442t⟩
theorem c4442t_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442t.values = true := by
  decide +kernel
noncomputable def c4442 : VerifiedNonhalting4 := ⟨c4442M,
  GhostNGram.check_neverHalts c4442M c4442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4442t_closed)⟩
noncomputable def c4443M : Machine 4 := unpackMachine4 21404644477
noncomputable def c4443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f320fc703230c8ccc3f30c0c00c03f03c300f1
noncomputable def c4443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fff3f03ff3ce33cf30ecfcb00ec338ff3
noncomputable def c4443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4443tl c4443tr
noncomputable def c4443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4443t⟩
theorem c4443tl_closed : every (GhostNGram.checkLocal c4443M c4443S 1) c4443tl.values = true := by
  decide +kernel
theorem c4443tr_closed : every (GhostNGram.checkLocal c4443M c4443S 1) c4443tr.values = true := by
  decide +kernel
theorem c4443t_closed : every (GhostNGram.checkLocal c4443M c4443S 1) c4443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4443tl c4443tr (by decide +kernel) c4443tl_closed c4443tr_closed
noncomputable def c4443 : VerifiedNonhalting4 := ⟨c4443M,
  GhostNGram.check_neverHalts c4443M c4443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4443t_closed)⟩
noncomputable def c4444M : Machine 4 := unpackMachine4 21436644477
noncomputable def c4444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccf3f0ff0fe3fcb03ecffb03203c43f133300300fc0c0c3f30cf2
noncomputable def c4444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4444t⟩
theorem c4444t_closed : every (GhostNGram.checkLocal c4444M c4444S 1) c4444t.values = true := by
  decide +kernel
noncomputable def c4444 : VerifiedNonhalting4 := ⟨c4444M,
  GhostNGram.check_neverHalts c4444M c4444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4444t_closed)⟩
noncomputable def c4445M : Machine 4 := unpackMachine4 22659092477
noncomputable def c4445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc80f20f34fcdc0c8f0c03c4c0c00c03300c30ccd
noncomputable def c4445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff0fccff30fcb3f233cfc3f
noncomputable def c4445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4445tl c4445tr
noncomputable def c4445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4445t⟩
theorem c4445tl_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445tl.values = true := by
  decide +kernel
theorem c4445tr_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445tr.values = true := by
  decide +kernel
theorem c4445t_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4445tl c4445tr (by decide +kernel) c4445tl_closed c4445tr_closed
noncomputable def c4445 : VerifiedNonhalting4 := ⟨c4445M,
  GhostNGram.check_neverHalts c4445M c4445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4445t_closed)⟩
noncomputable def c4446M : Machine 4 := unpackMachine4 22659116477
noncomputable def c4446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8fcdc0c80f100c0c0c3c30ccd
noncomputable def c4446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3fcfc8cf33fcc33f
noncomputable def c4446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4446tl c4446tr
noncomputable def c4446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4446t⟩
theorem c4446tl_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446tl.values = true := by
  decide +kernel
theorem c4446tr_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446tr.values = true := by
  decide +kernel
theorem c4446t_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4446tl c4446tr (by decide +kernel) c4446tl_closed c4446tr_closed
noncomputable def c4446 : VerifiedNonhalting4 := ⟨c4446M,
  GhostNGram.check_neverHalts c4446M c4446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4446t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
