import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c390M : Machine 4 := unpackMachine4 17024759287
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c2000f00300c403d0000c000030c02
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 17024759327
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c000030c02
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 17024759347
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c000030c02
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 17024759367
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f0308003c00c03d000800c0000c0000c4c02
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 17024759387
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c2000f00300c403d0000c000030c02
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 17024759427
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 17024759467
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 17024759487
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 17024759527
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0cc3000cc00f30000c0000003000cc00030c0
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d000f4c03d00cf40031300f0033c30cf00331
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30030f30b3cc23000f30c2cc00800c20c3080cc2
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcc03f00cff3cc30c30f30c30f30c003f
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 17024759567
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 17024759587
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f43002000c40c31000f43300000f03c0000000300000c000c3c
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0cc0c00c33030ccc030f00cc0030cc0800c20c00cc303
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 17024775207
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f4033d00cc73cc0000c4003d0330030c0cc3033000000003000003003cc0
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003fcf308c003300ff30c20330800c20c00b30020c3083cc2
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 17053583207
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f08c0ec00c03d30080310000c0003c40c2
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 17085583207
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f08c3ec00c03d30080310000c0003c40c2
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 17024791207
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c00c03d0000c0000c4c02
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 17024799207
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0080c31000f40c3d00c0033000000030000f0000031
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0030cc0c3000fccc030cc0800c23000cc303
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 17091847327
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080cec00cc31000000c00c4c02
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 17091847387
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce000f00330c4c02000000c00c40c2
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 17091847527
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc4c0230c4331ccc433c00c70c000000c000f3031
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33fc30c03fc0ff0cec00ccc2030b0c2033b303
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 17091847587
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c2ccc4f31300b03130c433c000003c00c4331
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccff0c300ff03fc00f30333080cec3380c3
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 17095095207
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080cec00c00d000003130c4c02
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 17095175207
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4c02ccc4f3100f703130c70c000000c000c4331
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33fc30c03fc0ff0cec00ccc2030b0c2033b303
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 17107847207
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0833310c0083c020c0c40c31000000300000c43c31
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3030cccc3000fccc03003380cce3000cc303
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 17111047207
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308f313008f0230c43310000031c0c7331
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33fc00f30333080cec33b0c3
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 17117447207
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30830020f0083302030c43c310000000310c0c43331
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3030cccc3000fc030303338c0033300cc303
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 17123847327
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203fb00300c4c31000000c3030c02
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 17139847227
noncomputable def c416tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc81a5998ca5819530021381d1532066359a4c4153166635901532000021a4c3206886632960654c2198d640415308663590000005998d618000000000080000002198d6183206800007880654c5998d640
noncomputable def c416tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x85180800008d6146023105598d664c5532066328f6954c80001e3da401950002193131054000864c400000000850119532359381d1054c8d64e0740000198d61404019566359931
noncomputable def c416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 287298961072244) c416tll c416tlr
noncomputable def c416trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x31054000031e8654c8ca3d0820065566633169531d0002136654c7598d64d9800068d66635654c4235998d5800060086635631054866330a8c4155998cc2a54c4002198d5801952198cc5a
noncomputable def c416trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x195323599763d054c8d665d8f54c40001e54fc654c00865d8f415300219763c0006000095170001998d6545c654c0000080319530078f4209054c01e3d082415300000200d53106632953f
noncomputable def c416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 287301311910018) c416trl c416trr
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1739461757962) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x5998c86630007a35990086598d6663280008000080000), (unpackWindows 8 3 6 0x54c80c41500655531041530654c000180000), c416t⟩
theorem c416tll_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tll.values = true := by
  decide +kernel
theorem c416tlr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tlr.values = true := by
  decide +kernel
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 287298961072244) c416tll c416tlr (by decide +kernel) c416tll_closed c416tlr_closed
theorem c416trl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trl.values = true := by
  decide +kernel
theorem c416trr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trr.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 287301311910018) c416trl c416trr (by decide +kernel) c416trl_closed c416trr_closed
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1739461757962) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 17139847267
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x68800050a00000114c08000764530201a28bb2aa400057b228101a20022aa4068b2ecaa93455765d9a0d155d8fd643454045d9a000032bd9180000000040000022bd9183454043f5900000002281
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x345404573dcd155d95cf7000c000a25e2acb2ec7d63454000100c00357b28978ab20021f58068a2bd54a01a2caf55280030115ec68ab48bb2efa2ad32ecbbe000d7657b1a2aca2ec7d6
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382901578686) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x657a8af6ecb8117bb2a0456bd932ec45d800200010000), (unpackWindows 4 3 5 0x1a268a80030000), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382901578686) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 17139847287
noncomputable def c418tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd1532bd668d5d4caf59a3575758fd5c34548af59a357522bd6683454043f573575010fd5c0000000040000022bd9180000caf6460d15758fd5c
noncomputable def c418tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15aba2bd53256aecaf54c8000764530201a200014295ab8000c2256af5eb2aa55ab8008ae100015ec8a040688008aa901a35eb2aa40000045302
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c418tll c418tlr
noncomputable def c418trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22ad7595edebab5d657b7aeabd7ac7d68ab40457b7aead0115ede8aae0021f5aeab80087d6000dd657b18068a2bd54a01a2caf552a2abd7ac7d6
noncomputable def c418trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd157595bf7d5d5d656fdeead57acbbf34540456fdf5750115bf78ab40022efeead0008bbfd5f0000100c0030002897000d5eca25e2ad57acbbf
noncomputable def c418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 898990343171) c418trl c418trr
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806444742) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x32bd457bd65408ad7b2af5800200010000), (unpackWindows 8 3 5 0xbab515695ab80d1d5d468a80030000), c418t⟩
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tll.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tlr.values = true := by
  decide +kernel
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418trl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trl.values = true := by
  decide +kernel
theorem c418trr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trr.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 898990343171) c418trl c418trr (by decide +kernel) c418trl_closed c418trr_closed
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806444742) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 17139847347
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114c080006605302019e00226a4067a1b69a9019f66da6a4cf536cdb5400000008a040005a7981800000000400000227981833d40436d500004f30281
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x33d4044eb9ccf536d3ae733d4000100c0030002797000d3cc1e5deaa80086ce7aaa86d9b38067a279542000c044f2f800336d3cbe019f69e5509eaad9b66ce
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783070986) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4f289e6cdb21b66da6044e79836cd021a00200010000), (unpackWindows 4 3 5 0x19e67a80030000), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783070986) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 17139847367
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a20001428068a1fab2a00000114c08068a1ecad901a2c7b2b64000764530200015ec8a04d153d8fd6400000008a0400032bd9180000000040000022bd9183454043f5900688008aa9
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x345404573dcd153d95cf7346c043d9ac0030002897000d5eca25cd1b3d8f66b8ab2c7b1f5a2ac80087d68ab287b1f58068a2bd54a000c0457b180033d95ec601a2caf5528d150000403
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28103912234) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x657a8af5eca8115af64f63c087b1ec43d800200010000), (unpackWindows 4 3 5 0x1a268a80030000), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28103912234) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 17139847467
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fc003f03cfc00fe0cf0b303e3000c00c203cc43002000c4000000f00c0fc0c0c40cc2
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 17139847487
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14d6a2bd6ec6b5a043f770d1522bd6ec8a9a8af5bb22a6810fddc0000000040000022bd9183454043f7714d6810fddc
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15bb8000c2200000114c08000764530201a200014295bb8008ae100000008a0400057b228101a20022aa5bbb8008ae1
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844322227948) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd1500004038ab60457b794dd8115ede6b760457b794db80087d6000c0457b18068a2bd54a8aae0021f59adb80087d6
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ad68115bf734540456fde2a68115bf7535a0456fdd4dd8008bbf000c000a25c00357b28978ab60022efdadd8008bbf
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3812857218051) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1905757522978) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x115e8115af6400200010000), (unpackWindows 12 3 5 0x6b76a6ee2adb77756ee0345ad6a9ad8a9a68a80030000), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844322227948) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3812857218051) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1905757522978) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 17139847547
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3080cc20ffc40f310cfc43002000c4c3fc33ff00fc00000003c0303f03031
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffc0f3f3000c003f303ff33fe03ff800fe0ff0b303ecc3fb3ffe
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 17139847567
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fc003f03cfc00fe0cf0b303e3000c00c203cc43002000c4000000f00c0fc0c0c40cc2
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 17143095207
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf310fc4031c0c4c310c0330000030003000f00
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b3cd3008f0203370cd3fc400dc0343cd
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c425tll c425tlr
noncomputable def c425trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe3ffb0fe33f83fe30f8f3e0f0b3c23f080fe
noncomputable def c425trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fcc0f0c3cf0c33f
noncomputable def c425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c425trl c425trr
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425trl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425trl.values = true := by
  decide +kernel
theorem c425trr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425trr.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c425trl c425trr (by decide +kernel) c425trl_closed c425trr_closed
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 17143175207
noncomputable def c426tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc733100c703130c43c0cf030c000000c03300fc0
noncomputable def c426tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c20ff73fd300b33d03f4ff10fc73f10cf70fd
noncomputable def c426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c426tll c426tlr
noncomputable def c426trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8ffec3f8cfe0ff8c3e3cfb3c233083c23f080fe
noncomputable def c426trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fcc0f0c3cf0c33f
noncomputable def c426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c426trl c426trr
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c426t⟩
theorem c426tll_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tll.values = true := by
  decide +kernel
theorem c426tlr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tlr.values = true := by
  decide +kernel
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c426tll c426tlr (by decide +kernel) c426tll_closed c426tlr_closed
theorem c426trl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426trl.values = true := by
  decide +kernel
theorem c426trr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426trr.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c426trl c426trr (by decide +kernel) c426trl_closed c426trr_closed
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 17149447207
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff000fc0f3f3000f303e003f803c303308300200308303100000003103cc433c2
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 17344655207
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc2030b0c2c0cc00dc0340310000c00c0c4c02
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 17344695207
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc300200308c033000c4000d000003000cc000c00d
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 17367103207
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc20c3083002cccc4c00dcc00b303100cc400310000330000c0c43331
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f300cc003f300fcc0ce0333b3cc2033083cc200338ccce
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 17399103207
noncomputable def c431tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffc40ff10ffc433f1cfcc403f1ccfc40f310ccc733310c0c40000cc0000031cc0c43f31
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0b3cc20cf080cc20c30b30c20f30b300233f34300230f34c0cd3333403cd03f3400c2
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff833feccff83cfe033f8ccfecf3f830fe003f8c0fecccf83fc2cff0b303ecfcfb30fe
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff333fccf3f303fc03ff30cfcc03f00cfcc0330fffb3ffe000fc0f3f
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c431t⟩
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tll.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 17402303207
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c2330b00d30080c2c0c4c310000c0000c400d
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff03fb0fecf08fc230fb033
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 17344711207
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300fccc2030b0c200cf002c034002c0c400030000310034c02
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 17367143207
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30830c2300f43002cc00803310ccc40031000033000cc0c73331
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfcc033000fcc03f303380cce033083cc2cf308ccce
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 17373543207
noncomputable def c435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4031c0c4c31f300fc00000c003303fc0
noncomputable def c435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2ccf4f3d300b03d3fc7ff100f433d
noncomputable def c435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c435tll c435tlr
noncomputable def c435trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33383cecf380ce3308fc2303b0ce
noncomputable def c435trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc03f0ccf3333ccf03f
noncomputable def c435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c435trl c435trr
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c435t⟩
theorem c435tll_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tll.values = true := by
  decide +kernel
theorem c435tlr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tlr.values = true := by
  decide +kernel
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c435tll c435tlr (by decide +kernel) c435tll_closed c435tlr_closed
theorem c435trl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trl.values = true := by
  decide +kernel
theorem c435trr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trr.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c435trl c435trr (by decide +kernel) c435trl_closed c435trr_closed
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 17399143207
noncomputable def c436tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f43f1cfc4ff1c0c4c310000c0000c7c31
noncomputable def c436tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd30083fdcff4ffdc3f4cfd30f7c3d03f7cfd
noncomputable def c436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c436tll c436tlr
noncomputable def c436trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe33fbfc230f80fe0f0b3c2c308cc2f308fc2
noncomputable def c436trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0fffffb0330ffb3fe3ff803f
noncomputable def c436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c436trl c436trr
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c436t⟩
theorem c436tll_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tll.values = true := by
  decide +kernel
theorem c436tlr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tlr.values = true := by
  decide +kernel
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c436tll c436tlr (by decide +kernel) c436tll_closed c436tlr_closed
theorem c436trl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436trl.values = true := by
  decide +kernel
theorem c436trr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436trr.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c436trl c436trr (by decide +kernel) c436trl_closed c436trr_closed
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 17402343207
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c2330b03d30080c2c0c4c310000c0000c403d
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff03fb0fecf08fc230fb033
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 17344775207
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33d000c40331300f40cc00f30030c0000033000cc3033cc0
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f300cc003f300fc0cc20f30830c2cc00800c2cc30b3cc2
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 17351183207
noncomputable def c439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc70f133c70310000c0000c40f1
noncomputable def c439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30083fdcff40fd3fc403dc0f70fd
noncomputable def c439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c439tll c439tlr
noncomputable def c439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38c0e333b3c2c308cc20f08fc2
noncomputable def c439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f3b03300fc0ff
noncomputable def c439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c439trl c439trr
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c439t⟩
theorem c439tll_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tll.values = true := by
  decide +kernel
theorem c439tlr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tlr.values = true := by
  decide +kernel
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c439tll c439tlr (by decide +kernel) c439tll_closed c439tlr_closed
theorem c439trl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439trl.values = true := by
  decide +kernel
theorem c439trr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439trr.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c439trl c439trr (by decide +kernel) c439trl_closed c439trr_closed
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 17354383207
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c2c00b03d0008c0233c40f1c3c40310000c00c0c403d
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00fc033c0cf03f0f38c0e0338fc20f0b3c2003b3ce
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 17357583207
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c200f703d30080f1c3c40310000c00c0c4cf1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03300ff03f30383ce0f0b3c23f0b3ce
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 17367183207
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fc003f03cfc03ce0cf0b300e300cc00c2300f4300203cc40000cc00000310c3c40cc2
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 17383183207
noncomputable def c443tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c70f133c70310000c0000c7c31
noncomputable def c443tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff7c3d3fc403dc0f4cfd
noncomputable def c443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c443tll c443tlr
noncomputable def c443trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfecf08fc230f8cc230080c2c3083c2
noncomputable def c443trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fcff8ffec0cf03f
noncomputable def c443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c443trl c443trr
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c443t⟩
theorem c443tll_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tll.values = true := by
  decide +kernel
theorem c443tlr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tlr.values = true := by
  decide +kernel
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c443tll c443tlr (by decide +kernel) c443tll_closed c443tlr_closed
theorem c443trl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443trl.values = true := by
  decide +kernel
theorem c443trr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443trr.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c443trl c443trr (by decide +kernel) c443trl_closed c443trr_closed
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 17386383207
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30b0c2330bc02c0f4c02030bcf1c3c4cf1c0c4000300003103c403d
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03ff0333ffbffe00fc3fe33fbcfe30fb3c23f0bfc2f0fb3fe
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 17389583207
noncomputable def c445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc403dcfc7cf10fc4ff1c3c703103c7c000000c0000c4cf1
noncomputable def c445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c02030bffdcff4ffd3008cfdf3f40fd30f7c3dc3f43fd
noncomputable def c445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c445tll c445tlr
noncomputable def c445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe3ffbcfef0f8cfe0ff8fc2ff083c2330bcc2cf08c3e
noncomputable def c445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03fc03fc0cfc33c0ff0ff
noncomputable def c445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c445trl c445trr
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tll_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tll.values = true := by
  decide +kernel
theorem c445tlr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tlr.values = true := by
  decide +kernel
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c445tll c445tlr (by decide +kernel) c445tll_closed c445tlr_closed
theorem c445trl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445trl.values = true := by
  decide +kernel
theorem c445trr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445trr.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c445trl c445trr (by decide +kernel) c445trl_closed c445trr_closed
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 17399183207
noncomputable def c446tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc70f133c70310000c0000c40f1
noncomputable def c446tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30083fdcff40fd3fc403dc0f70fd
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c446tll c446tlr
noncomputable def c446trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8c3e33fb3c2c308cc20f08fc2
noncomputable def c446trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3ffb03300fc0ff
noncomputable def c446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c446trl c446trr
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c446t⟩
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tll.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tlr.values = true := by
  decide +kernel
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446trl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446trl.values = true := by
  decide +kernel
theorem c446trr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446trr.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c446trl c446trr (by decide +kernel) c446trl_closed c446trr_closed
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 17402383207
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c233083c2030b03d300b0c233c40f1c3c40310000c00c0c403d
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc03fc0ff0ff3ff83fecffb0fe30f80fe33fb033
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 17344791207
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc2030b0c2c0cc03dc0f40310000c00c0c4c02
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 17344799247
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f4c02f0300310000c003033031
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 17344799267
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02030803dc0f7002f0300310000c003033031
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf3f3cc03fc0cc0f3330bcc200cf0f3
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 17344799287
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f4c02f0300310000c003033031
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 17344799327
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc003f0c00800c2300ccf00c000c4000c0000330000c030c03d
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 17344799387
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02030803dc0f4c02f0300310000c003033031
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcf300ff03f03cf0f3330bcc2c0cccf3
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 17344799467
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00803dc0f4c02f0f00310000c0030f3031
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf3f3cc03fc0cc0f3c308cc2f30b0f3
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 17411847327
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cc03f033b0c2330b0ce300b03130c400c000300000c40c2
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 17411847527
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00b30020ccc7303100cc73331c0cf3003c00cf00cc000000c0c0333000031
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003f33338c033300ff3cc2303380cc20c30b30c20f3080cce
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 17411847547
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3080f1c3c4c0200c7031000300000f0c31
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03300ff03f30380ce0f0b3c23f0b0ce
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 17415095207
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cc03f033b0c2330b0ce3008c3100340310003000c0c40c2
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 17415175207
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00b300200cf73331c00f7033d00cc40031cc0c40cc000000c0c0333003331
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003f33338c033300ff3cc2303380cc20c30b30c20f3080cce
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 17427855207
noncomputable def c460tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b802e954016e00ba55005a229ea8c0068aa7aa3005a2a9ea8c006880baa3005a202ea8c19970000508000000004019970000100665c00014a00688a7aa30
noncomputable def c460tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd3d5391400b4f54e458b32002a6e40031754e45002c5d5391400000022818b320001c5416e2a7a55005b829e954006e2a7a5508b120000a062cc80029b9
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29538886992) c460tll c460tlr
noncomputable def c460trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5a202e98a81688a7a62a0001a54ec68d160005d26b458001749800b4f4a9f100000114c0800b174a9f18b320029d34003174a9f1000d3d2a7c4068800060a
noncomputable def c460trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb458014f3aed160153ceb002c5d2a33c00b4f4a8cfb45800173aed160153d663458000120ed160053d660001a54ed68d160053d663458054f5980030002897
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96815523370) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2391357269837) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa9e853d00ba02a6014e7a5174a001400140010000), (unpackWindows 8 3 5 0x8b32005816880d1b45868b00030000), c460t⟩
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tll.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlr.values = true := by
  decide +kernel
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29538886992) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trl.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trr.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96815523370) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2391357269837) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 17427863207
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3002cc00b0c0dc0cc40c0d330370031cc0c73300000003300000c40331
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc0cff003f300cc003f300ff0cc23330830c2c0308c0c203308c0ce
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 17427871207
noncomputable def c462tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x62ae5c4a2c5eab8000615d2ae0001854000000228161920000a05ea4800028162ae000185406d4a38928019f28e24a0147ca38928051e02e24a0000000010055d802e246006780b892855d928e24a014d4a38928
noncomputable def c462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x291c4a3a74abc712645000d1c4a3a58abc7126457aae5c499174ab97126457aaf1c4991400a4712d3d00285c4b4f40034712d3dd2af1c4a2c74ab97128b162af1c4a2c5eabc7128b1000c5c4b4f58ab9712645
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107645175985) c462tll c462tlr
noncomputable def c462trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb15894717814d4a3854a00018946948147ca3854a053402e15295764a3854a01b528e152814780b854aa3d4001709957600b854abb0c00170980000045302019e00014280006251a1a33d4001709806d00b854a
noncomputable def c462trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa6958946f8e8f56251be336958946f8e9a50005be3a3d40016f8cda50005be3bb158946f8c00a47127c7000c0009e5c00a17127c7bb0c000120e8f56251c5e3695894717a9a56251c5e33d4000120eec50005be3
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890503502942) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474784396034) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x947002e23891712c4a200140010000), (unpackWindows 17 3 5 0x29a01b5a55deabb15700280a3c067aaeca6946d2a8f519eabb1576180030000), c462t⟩
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  decide +kernel
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107645175985) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890503502942) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474784396034) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 17427879207
noncomputable def c463tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2140400006de499194462400001404000655b7928029d3956de4a011289000005010001856de4a0001914957962874e45255e58a00191005796280000000000801d3910057961874e44015e58a0a74e15b79280
noncomputable def c463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x21460200001e4991808e80d79255b793a03400056de4680d79255b7974e4400001809129d00014e6d44a75e49539b4000655e5a0450001857968114a74e15e5a04529d3957968114680d00015b79
noncomputable def c463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301942339573049) c463tll c463tlr
noncomputable def c463trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x644a79255e7639129e49579d8019155b78a4a0064456de2929d39115b78a4a74e4556de2929d3a00056de3600681255b78d8e44a00015e263911800057898644a00015e2600680015b78d9d3a04956de36
noncomputable def c463trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x644a4956dd7b39129255b75ec644a0056dd7b74e81255e356c00066de4916739128015b75ec01a000578d5b74e80015e356c000600009117191280000240ca74e0000111729d39b792455c01a049578d5b
noncomputable def c463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250989298845955) c463trl c463trr
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1722281888266) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x156de15b79255e00579255b0056de4956de480005000080000), (unpackWindows 11 3 6 0x1d3a000681129d74e44019129d38e44a19128e446000180000), c463t⟩
theorem c463tll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tll.values = true := by
  decide +kernel
theorem c463tlr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlr.values = true := by
  decide +kernel
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301942339573049) c463tll c463tlr (by decide +kernel) c463tll_closed c463tlr_closed
theorem c463trl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trl.values = true := by
  decide +kernel
theorem c463trr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trr.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250989298845955) c463trl c463trr (by decide +kernel) c463trl_closed c463trr_closed
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1722281888266) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 17427895207
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ec880b45c97b2345d17240004ad2281000c5a4acf40032e92b3d019f45d24c1ec48000281000000004000005256918019e02d24c00000002281
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf616928db33d8ba4a36ccf60000483000c0009e5c0034ad279733d85a2e918cf62e8ba4600016914c08067800060a33d80016898067d25664a
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1495a8ba00b495a4ba48b492e8b2d1600140010000), (unpackWindows 4 3 5 0x19e67b00030000), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 17427903207
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc73f31030c43c31cf0c400310c0c433000000003000fc033031
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330d33c34cc0dcf034c30d30037300dcf3c733f1cffc40c0d
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30338ccce0fc0800c20033830020f00b33cdcc3373ccdcff343302
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fcccf330fcccff330ccccf3333f38c033330ccc0f3
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 17427911207
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc733310f0c73031030c73c31000c433000fc003c0000000300000c003031
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf33733cdcfc373c0dccc3730cdcc0373ff1000373cf1cfcc730f1ccfc40c0d
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3338ccce00338c30e33c38c0ce300383f02003083c020000830020cc08cc0e
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fcc3f3303ccccf333fcccc3330cccc03333f380033030cccf33
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 17427935207
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c230338c033cc0c40c3d000003300000c43002
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071
