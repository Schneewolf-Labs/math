import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c2397M : Machine 4 := unpackMachine4 2651475217
noncomputable def c2397tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c1f0304f0f0fc3c000c13ccc3f330000c0c0300ccc030f0
noncomputable def c2397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff4fcfdff3f403fd033f43cfdcc304c03df00f73cfd
noncomputable def c2397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c2397tll c2397tlr
noncomputable def c2397trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333323cccbfc3200cc833320f0cb3c323cff7f3fd030c8fc32
noncomputable def c2397trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33ff30f0c33cf0cfcc00c330f00c38c30ef0c38f30f
noncomputable def c2397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2397trl c2397trr
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2397t⟩
theorem c2397tll_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tll.values = true := by
  decide +kernel
theorem c2397tlr_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tlr.values = true := by
  decide +kernel
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c2397tll c2397tlr (by decide +kernel) c2397tll_closed c2397tlr_closed
theorem c2397trl_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397trl.values = true := by
  decide +kernel
theorem c2397trr_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397trr.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2397trl c2397trr (by decide +kernel) c2397trl_closed c2397trr_closed
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 2661075217
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffdf30703d0ff40c1c304cf000c3030f3c0cc1
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cf3efcf8c03fcc833e0ccb3323ccb33e
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 2664275217
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffdf30703d0ff40c1c304cf000c3030f3c0cc1
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cf3efcf8c03fcc833e0ccb3323ccb33e
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 2753875217
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f703d03f4cfd0307cf0c007c3000c0c3033c30c1
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303ff32300fc0fcccbc320ccb0323ff7ffd30c8f32
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 2945875237
noncomputable def c2401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03070c1c0f400c00c0cf0f3c300c
noncomputable def c2401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffcc8c03333f3323ff7ffd0cc8f32
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2401t⟩
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tl.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tr.values = true := by
  decide +kernel
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 2945875277
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdc0f40c1c3040fdc033cf00033c3000c0c3033c3001
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf300cf32fcc8c0f0cc8c32f0cbffdcff4ffd00cb332
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 2945875337
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f430fdf000400c1300f430f030030f030000c03030fc0c0c001
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00f0c33f30030c03cf00f3c0cbf032fc3f403fd0c0c80332
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 2945875377
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f40fdc30703dc3f7001003300c33c003030c3c30f3c00c1
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf300cf32fcc8c0f0cc8c32f0c80323ff7ffdc0cb332
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 2945875397
noncomputable def c2405t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c30cf00cc800030c00c00c1300f4000c000c030f03003003fd
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2405t⟩
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405t.values = true := by
  decide +kernel
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 2945875477
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff703d03070c133f403cc0f0cf000c3c30f3c3001
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffcc8c03f03c332ccc8c323ff7ffdf0c8f32
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 2945875537
noncomputable def c2407t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf00ff40332cc00c00c1000c030f0300f0c03d
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2407t⟩
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407t.values = true := by
  decide +kernel
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 2945875597
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c33c003040cc10f3c0c03c000c003300c3c0033c
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c3cc3cf30c30cf0c30f30c300ff40332cc00c0cc3
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 3083475217
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f703d03f4cfd0307cf0c007c3000c0c3033c30c1
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf300c00ec038c0f3cc8332ccc8c32fff4032f0cbf32
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 3093075217
noncomputable def c2410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f4f0fd00304c03d003f430f030004f030000c03030fc0c3c001
noncomputable def c2410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00f0c33f30030c03cf00ffc0c8033200ff430323c0c8c00e
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c2410t⟩
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tl.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tr.values = true := by
  decide +kernel
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 3115475217
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff7cfdc0f4cfd0ff70010304cf000c3c30f3c30c1
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc0f8c03f03cf32fcc833230cbc32ccc803e
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 3125075217
noncomputable def c2412t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf00cc8c03ecc00cc03d000c030f00030403fd
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2412t⟩
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412t.values = true := by
  decide +kernel
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 3265875217
noncomputable def c2413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc0f4cfdf3f70010304cf000c3c30f3c30c1
noncomputable def c2413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3230cfc0f0ccb332fff4c32f0c8f32
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2413t⟩
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tl.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tr.values = true := by
  decide +kernel
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 3339475217
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdc0f40fd33f40c1c007c0133c003030c3c30f3c30c1
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf30ccc0ef038c0f3cc8332ccc8c32fff7032f0cbf32
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 3371475217
noncomputable def c2415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfdc30703df3f7001f004cf000c3c30f3c00c1
noncomputable def c2415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc3330fbc3ef03f3323ccbc32fff4c320ccbf32
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2415t⟩
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tl.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tr.values = true := by
  decide +kernel
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 3393875217
noncomputable def c2416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc0f4cfdf3f70010304cf000c3c30f3c30c1
noncomputable def c2416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3230cfc0f0ccb332fff4c32f0c8f32
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2416t⟩
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tl.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tr.values = true := by
  decide +kernel
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 3585875237
noncomputable def c2417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40c1c30703d00300cc00c0cf0f3c30cc
noncomputable def c2417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffcc8c33333f3323ff7ffd0cc8f32
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2417t⟩
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tl.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tr.values = true := by
  decide +kernel
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 3585875337
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f7c03d033f7c0c100304c0c1300f4c0cc3c3c3f0f0fccc000300ccc0f3300c3c3c0cc
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33c30cf3c33cf30fcc0cc330ffcc3cf33200cc833323cff7fcfd00ff433fdfcff7f332
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 3585875377
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03070c1c0f40cc00c0cf0f3c30cc
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffcc8c33333f3323ff7ffd0cc8f32
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 3585875397
noncomputable def c2420tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff00cfc0f3f03f3c03cf0cf3c3fcf0fc3c330f03c3c3f030000c0f0300c3c00cf0
noncomputable def c2420tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f30c001f0f33fccc30f30cfcccf333cccc0f3300ccc30333c0cc33330fccc
noncomputable def c2420tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2420tlll c2420tllr
noncomputable def c2420tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00f4c33d33f0403c130f04c03d333040cc1c3304c0c10030700c1f0307ccc1
noncomputable def c2420tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff433fd00ff4ccfdf33f4c3fd3c3f430fdcc3f4c0fd33cf7cf3df03f7f0fd
noncomputable def c2420tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c2420tlrl c2420tlrr
noncomputable def c2420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245761) c2420tll c2420tlr
noncomputable def c2420trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333230ccbc332fc0cb30323c0c80332cfff7cffd0fff40ffd3cff7f3fd33ff43032
noncomputable def c2420trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcccff33fcccf33333cccc3f3300ccf3f32cc0cc0f323cccbf3320fcc83333
noncomputable def c2420trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2420trll c2420trlr
noncomputable def c2420trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3cc30ff0c3f330ffc03f300f3c03f33f3cc3cf3cf3cffcc030f
noncomputable def c2420trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff3cffcf3cf3c33cfccf3c3fcf3f33c3ccfcf33cf0cf0c33f30cffc33ffccf
noncomputable def c2420trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c2420trrl c2420trrr
noncomputable def c2420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c2420trl c2420trr
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c2420t⟩
theorem c2420tlll_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tlll.values = true := by
  decide +kernel
theorem c2420tllr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tllr.values = true := by
  decide +kernel
theorem c2420tll_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2420tlll c2420tllr (by decide +kernel) c2420tlll_closed c2420tllr_closed
theorem c2420tlrl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tlrl.values = true := by
  decide +kernel
theorem c2420tlrr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tlrr.values = true := by
  decide +kernel
theorem c2420tlr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c2420tlrl c2420tlrr (by decide +kernel) c2420tlrl_closed c2420tlrr_closed
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245761) c2420tll c2420tlr (by decide +kernel) c2420tll_closed c2420tlr_closed
theorem c2420trll_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trll.values = true := by
  decide +kernel
theorem c2420trlr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trlr.values = true := by
  decide +kernel
theorem c2420trl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2420trll c2420trlr (by decide +kernel) c2420trll_closed c2420trlr_closed
theorem c2420trrl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trrl.values = true := by
  decide +kernel
theorem c2420trrr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trrr.values = true := by
  decide +kernel
theorem c2420trr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c2420trrl c2420trrr (by decide +kernel) c2420trrl_closed c2420trrr_closed
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c2420trl c2420trr (by decide +kernel) c2420trl_closed c2420trr_closed
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 3585875537
noncomputable def c2421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fd0c3f730fd300f7c00100304c0fd303f033f0ccfc3f030000c0f0300c3c0c001
noncomputable def c2421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cf0c33c33cf3c03f3033cc03ff00ffc0cb30323c0c8cffd00ff40ffd0c0c80332
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2421t⟩
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tl.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tr.values = true := by
  decide +kernel
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 3585875597
noncomputable def c2422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffc300043ff0303f00ffc0c3c033f0000c0f030fc0c00ff0
noncomputable def c2422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff4f0fdfc3f403fd303f430fd003040fc1300f730fd
noncomputable def c2422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245761) c2422tll c2422tlr
noncomputable def c2422trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f303fcc0f32cc0cc33f33c0cbf03233ff43032cc0c80332
noncomputable def c2422trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c33cfccf3c3fcffc03c30cfcffcf300f3c03f30cf
noncomputable def c2422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c2422trl c2422trr
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2422t⟩
theorem c2422tll_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tll.values = true := by
  decide +kernel
theorem c2422tlr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tlr.values = true := by
  decide +kernel
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245761) c2422tll c2422tlr (by decide +kernel) c2422tll_closed c2422tlr_closed
theorem c2422trl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trl.values = true := by
  decide +kernel
theorem c2422trr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trr.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c2422trl c2422trr (by decide +kernel) c2422trl_closed c2422trr_closed
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 3723475217
noncomputable def c2423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd03f70fdf3f70c1c0040c133c003030c3c30f3c303d
noncomputable def c2423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf30cc0cec338c0ffccb3323ccbc3200c8c320cc800e
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2423t⟩
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tl.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tr.values = true := by
  decide +kernel
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 3733075217
noncomputable def c2424tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3f43cfd3f3f7c03df0304c03d033f400c13c3c3f0f0fccc000300ccc0f3300c3c0c0c1
noncomputable def c2424tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33c30cf3c33cf30fcc0cc330ffcc3cc0ce3cccbf33200cc833fd3cff7f3fd0cccbc0ce
noncomputable def c2424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2424tl c2424tr
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c2424t⟩
theorem c2424tl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tl.values = true := by
  decide +kernel
theorem c2424tr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tr.values = true := by
  decide +kernel
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2424tl c2424tr (by decide +kernel) c2424tl_closed c2424tr_closed
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 3755475217
noncomputable def c2425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff7cfdc0f4cfd0ff70010304cf000c3c30f3c30c1
noncomputable def c2425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc3303fb0fef03cf32fcc833230cbc32ccc8c3e
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2425t⟩
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tl.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tr.values = true := by
  decide +kernel
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 3765075217
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fdcc3f4f0fd303f400c1300f430fd3000433f0ccfc3f030000c0f0300c3c3c001
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cf0c33c33cf3c03f3033cc03ff00f00cc8f032fc0c8303203ff4cffdcc0c8c0fe
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 3845075217
noncomputable def c2427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00e333cf320ccb332fcc8ffd0ff73fd030403033c3cf0c307ffd
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2427t⟩
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  decide +kernel
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 3848275217
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70c103f70fdf3c000100c0c3033c00c1
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff32c038c0f0ccb332fff4032c0c8f32
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 3851475217
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f00e303cccfccc8f3200cb0320ccbf32
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 3918675217
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40c100c0cf0f3c30c1
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c003333ff320ccb3323ccb00e
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 3982675217
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff40010304cf000c0c30f3c30c1
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00e000cc0fccc8f3200cb0320ccbf32
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 4046675217
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00e000cc0fccc8f3200cb0320ccbf32
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 4110675217
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40c100c0cf0f3c30c1
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c003333ff320ccb3323ccb00e
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 4238675217
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc100ff400c10c3040cc130cc030f0000c0c03000cc03cf0
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c0cc3c330c30cfc000c00c330038030e30c3b00c3
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 4302675217
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f70c103f4cfdc007cf00007c3000c0c3033c00c1
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf000ff32c038c0fcccbc320ccb032fff403230c8f32
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 4366675217
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00e000cc0fccc8f3200cb0320ccbf32
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 4430675217
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0323ff43fdcff7ffd03f40c1c304cf000c0c30f3c30fd
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303c00fc03fc0f300c003c00ff32ccc8f32c03bc03
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 4558675217
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c033303cccf3ccbf32c0c8332cccb00e
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 4622675217
noncomputable def c2439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff4c0100c0cf0f3c00c1
noncomputable def c2439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc038033333ff320ccb3323cc800e
noncomputable def c2439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2439tl c2439tr
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2439t⟩
theorem c2439tl_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tl.values = true := by
  decide +kernel
theorem c2439tr_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tr.values = true := by
  decide +kernel
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2439tl c2439tr (by decide +kernel) c2439tl_closed c2439tr_closed
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 4686675217
noncomputable def c2440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc038033f03f3323cc8c32fff70320ccbf32
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2440t⟩
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tl.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tr.values = true := by
  decide +kernel
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 4750675217
noncomputable def c2441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40c100c0cf0f3c30c1
noncomputable def c2441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc33333f00eccc8f32fcc8033
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2441t⟩
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tl.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tr.values = true := by
  decide +kernel
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 4878675217
noncomputable def c2442tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1cfc0ff0ffc0cf0f3c00f000c0c30c3c03f0
noncomputable def c2442tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83323ff7ffd00cb0fd0ff7fc1cf04fc103f73fd
noncomputable def c2442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2442tll c2442tlr
noncomputable def c2442trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b3cefc380cec33830ecc3800e3ccbf32c038f0e
noncomputable def c2442trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3c00f303c3f303cf0f3cfcc0cf
noncomputable def c2442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2442trl c2442trr
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2442t⟩
theorem c2442tll_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tll.values = true := by
  decide +kernel
theorem c2442tlr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tlr.values = true := by
  decide +kernel
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2442tll c2442tlr (by decide +kernel) c2442tll_closed c2442tlr_closed
theorem c2442trl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442trl.values = true := by
  decide +kernel
theorem c2442trr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442trr.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2442trl c2442trr (by decide +kernel) c2442trl_closed c2442trr_closed
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 4942675217
noncomputable def c2443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40c100c0cf0f3c30c1
noncomputable def c2443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c033333ff320ccb3323ccb00e
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2443t⟩
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tl.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tr.values = true := by
  decide +kernel
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 5070675217
noncomputable def c2444tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf3c0ff000c0c3033c3ff0
noncomputable def c2444tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b3323ccbf3200cb032cff4ffdfff4332
noncomputable def c2444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2444tll c2444tlr
noncomputable def c2444trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf0f30fcf3f3cf38033033b0ce0f380f3
noncomputable def c2444trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccf003cc0f033fccf
noncomputable def c2444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2444trl c2444trr
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2444t⟩
theorem c2444tll_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tll.values = true := by
  decide +kernel
theorem c2444tlr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tlr.values = true := by
  decide +kernel
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2444tll c2444tlr (by decide +kernel) c2444tll_closed c2444tlr_closed
theorem c2444trl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444trl.values = true := by
  decide +kernel
theorem c2444trr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444trr.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2444trl c2444trr (by decide +kernel) c2444trl_closed c2444trr_closed
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 3861075217
noncomputable def c2445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03f70fd33f7cf00307c3000c0c3033c30c1
noncomputable def c2445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc038c0ff03f3323ccb0323ff7ffd0ccbf32
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2445t⟩
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tl.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tr.values = true := by
  decide +kernel
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 3864275217
noncomputable def c2446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd0c00730010030430f0000c03030cc0c00001
noncomputable def c2446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf30038300fcc03c033200ff40032300c8000e
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2446t⟩
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tl.values = true := by
  decide +kernel
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tr.values = true := by
  decide +kernel
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 3867475217
noncomputable def c2447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ffccb00ef03c332ccc8c32fff7032f0c8f32
noncomputable def c2447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2447tl c2447tr
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2447t⟩
theorem c2447tl_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tl.values = true := by
  decide +kernel
theorem c2447tr_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tr.values = true := by
  decide +kernel
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2447tl c2447tr (by decide +kernel) c2447tl_closed c2447tr_closed
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 3934675217
noncomputable def c2448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf000cc030c38332c03b30e3304cf0030433000c3030ccc03fd
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2448t⟩
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  decide +kernel
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 3998675217
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fd33f40fdc3f7cfd0307cf0c007c3000c0c3033c30c1
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303cc03f00fc0ffccb3323ccbc32c0c8c320ccb00e
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 4062675217
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc03f00cc0f3ccbf32c0c8332cccb00e
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 4126675217
noncomputable def c2451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3fd3ff7ffd03070c100c0cf0f3c03fd
noncomputable def c2451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300fc03333c0033ccbf32c03b003
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2451t⟩
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tl.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tr.values = true := by
  decide +kernel
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 4318675217
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ccb00e300c03d00c0cf003043fd
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 4382675217
noncomputable def c2453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4cf000c0c30f0c3cf0
noncomputable def c2453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c8ffdf3f43fdcff7ffd
noncomputable def c2453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2453tll c2453tlr
noncomputable def c2453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c038c0ef03bf320ccb3323cc800e
noncomputable def c2453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333f00f300fc03003cc0f
noncomputable def c2453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c2453trl c2453trr
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2453t⟩
theorem c2453tll_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tll.values = true := by
  decide +kernel
theorem c2453tlr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tlr.values = true := by
  decide +kernel
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2453tll c2453tlr (by decide +kernel) c2453tll_closed c2453tlr_closed
theorem c2453trl_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453trl.values = true := by
  decide +kernel
theorem c2453trr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453trr.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c2453trl c2453trr (by decide +kernel) c2453trl_closed c2453trr_closed
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 4446675217
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd00cb3fdc3f43fd3ff40c1c304cf000c0c30f3c00fd
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f003f00ff03f00e300cf320ccb332fccbc03
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 4574675217
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f30cfc33f03cf32fcc8332fff7032cccb00e
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 4638675217
noncomputable def c2456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032fff4032cff70fd0ff4ffdc307c010304cf000c0c30f3c00fd
noncomputable def c2456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303c00fc03fc0f30ccc0ef03bf32ccc8f32c03bc33
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2456t⟩
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tl.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tr.values = true := by
  decide +kernel
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 4702675217
noncomputable def c2457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdf3f70fd33f43fdc307cf00307c3000c0c3033c00fd
noncomputable def c2457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f30cfc33f03cf32fcc8332c0cbc32cccb00e
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2457t⟩
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tl.values = true := by
  decide +kernel
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tr.values = true := by
  decide +kernel
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 4766675217
noncomputable def c2458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc038c33f0cc3fd00c0cf00304332
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  decide +kernel
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 4958675217
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff7cfdc3f4cfd0ff40c1c304cf000c0c30f3c00fd
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0ccc0ff03ff32c03b332c0c83323cc8c33
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 5086675217
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3800ec03830e03043fd00c0cf03fc0332
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fcc0cf333cf33cf3803330cc0f3
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 3877075217
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f03e303cccfccc8f32fff70320ccbf32
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 3880275217
noncomputable def c2462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff4c0100c0cf0f3c00c1
noncomputable def c2462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f03e333ff320ccb3323cc803e
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2462t⟩
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tl.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tr.values = true := by
  decide +kernel
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 3883475217
noncomputable def c2463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc0f8c0ff03f3323cc8c32fff70320ccbf32
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2463t⟩
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  decide +kernel
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 4014675217
noncomputable def c2464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f40fdc3f7cfd0307cf0c007c3000c0c3033c30c1
noncomputable def c2464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303f03e300fc0f3cc8332ccc8c32fff7032f0cbf32
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2464t⟩
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tl.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tr.values = true := by
  decide +kernel
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 4078675217
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03303cccf3ccbf32c0c8332cccb03e
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 4142675217
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40c100c0cf0f3c30c1
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc00cc03333f03eccc8f32fcc8003
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 4334675217
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd00f703d0ff40c100c0cf0f3c30c1
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc0f8c03333cf32fff4332cccbf32
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 4398675217
noncomputable def c2468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40c100c0cf0f3c30c1
noncomputable def c2468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333c03eccc8f32fccb03e
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2468t⟩
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tl.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tr.values = true := by
  decide +kernel
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 4462675217
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3f43fdcff40c1c304cf000c0c30f3c00fd
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf003f00f303ff32c0fb332c0c83323cc8c03
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 4590675217
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30ccc0ff03cf32fcc8332fff7032cccb03e
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 4654675217
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdf0040c100c0cf0f3c30c1
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f0ccccfc0f8c3eccc8f32fccbc3e
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 4718675217
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc0f8c33f03f3323ccbc32fff70320ccbf32
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 4782675217
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40c100c0cf0f3c30c1
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333f03eccc8f32fcc8c33
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 4974675217
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf3ccbf32c0c8332cccb03e
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 5038675217
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3f43fdcff40c1c304cf000c0c30f3c00fd
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f0fe30ccc0ffccb03e0ccb3323cc80fe
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 5102675217
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3fd3ff7ffd03070c100c0cf0f3c03fd
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333f03e3ccbf3200f8c33
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 3893075217
noncomputable def c2477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0ccb03e030403033c03fd
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2477t⟩
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  decide +kernel
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 3896275217
noncomputable def c2478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f03e0cfb33e33043fd00c0cf00304332
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2478t⟩
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  decide +kernel
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 3899475257
noncomputable def c2479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f70c103f4cfdc007cf0f033c3000c0c3033c00c1
noncomputable def c2479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc0f8cf2f3c8c0f3cc8332ccc8c32fff7032f0cbf32
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2479t⟩
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  decide +kernel
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 3899475457
noncomputable def c2480tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x33be0003ac501f202377779550003a9d0000000c8055550003a9d000001bea7415f8000ca4000e46df3337c8800018000000000602aa38000180000e000de42bfc8000201
noncomputable def c2480tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf9d8004e37002a000d4feaaa800050f057e0011b9800a808dbfedf2a000143f3be0000892002a0027ea800036f3382e5540000e0800000643820554000123800011b79d6
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926026114) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11b7011a00100018000), (unpackWindows 11 3 5 0xaff3be1f3b01f3be56aaa8015e554aaa80038000), c2480t⟩
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tl.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tr.values = true := by
  decide +kernel
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926026114) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 4030675217
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd03f70fdf3f70c1c0040c133c003030c3c30f3c303d
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff30cc03330cc0ffccb3323ccbc32c0c8c320ccb03e
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 4094675217
noncomputable def c2482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03e330c3fd00c0cf00304332
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2482t⟩
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  decide +kernel
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 4158675217
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3f43fdcff40c1c304cf000c0c30f3c00fd
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff30f00f303ff32c0fb332c0c83323cc8cc3
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 4350675217
noncomputable def c2484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ccb03e330c33d00c0cf003043fd
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2484t⟩
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  decide +kernel
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 4414675217
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3333c33eccf80c30ff433200c0cf0030703e
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 4670675217
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef0f43fd0cc80c100c0cf0f004c3d
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3cc0cf333c0f330fbc3ef0cccf3
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 4734675217
noncomputable def c2487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0fbc3e33cc3fd00c0cf00304332
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2487t⟩
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  decide +kernel
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 4798675217
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3f43fdcff40c1c304cf000c0c30f3c00fd
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3303fc0ffccb03e0ccb3323cc8cf3
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 4990675217
noncomputable def c2489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03e33cc3fd00c0cf00304332
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2489t⟩
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  decide +kernel
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 5118675217
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8332c0f80c100c0cf03fc03fd
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c3f30ffb3fe33ccff3
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 5185875217
noncomputable def c2491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40c100c0cf0f3c30c1
noncomputable def c2491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333ff320ccb3323cc8003
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2491t⟩
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tl.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tr.values = true := by
  decide +kernel
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 5313875217
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f003c03cc0f3ccbf3200c8332ccc8003
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 5525075217
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cc00f3303f0c0300c3b0003c0c0c03fd0030430c1330c00030300c00c300c3c00332
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 5528275217
noncomputable def c2494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff400320030430c1003f43c300c3c03030000c0c030330c00c01
noncomputable def c2494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c30cf3003c300f3303ccc03c0c0cc00300c3b0003c300cc303
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2494t⟩
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tl.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tr.values = true := by
  decide +kernel
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 5534675217
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cc00f3303f0c03c000c0c03c0c0c03320c30403fd0c3c00030300c0cc3000304030e
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 5566675217
noncomputable def c2496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30400c10c3040cc130cc030f0000c0c03000cc03cf0
noncomputable def c2496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc00f30c3c30cfc030c0cc300cc8033ec000f0cc3
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2496t⟩
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tl.values = true := by
  decide +kernel
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tr.values = true := by
  decide +kernel
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 5579475217
noncomputable def c2497tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004cf000c0c30f0c3cf0
noncomputable def c2497tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdc3040fdc3f7cfd
noncomputable def c2497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2497tll c2497tlr
noncomputable def c2497trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e3ccbf320038332c0c8c32f0cb332
noncomputable def c2497trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333f00ff038003c00cc0f
noncomputable def c2497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2497trl c2497trr
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2497t⟩
theorem c2497tll_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tll.values = true := by
  decide +kernel
theorem c2497tlr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tlr.values = true := by
  decide +kernel
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2497tll c2497tlr (by decide +kernel) c2497tll_closed c2497tlr_closed
theorem c2497trl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497trl.values = true := by
  decide +kernel
theorem c2497trr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497trr.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2497trl c2497trr (by decide +kernel) c2497trl_closed c2497trr_closed
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 5611475217
noncomputable def c2498tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004cf000c0c30f0c3cf0
noncomputable def c2498tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdc3040fdc3f7cfd
noncomputable def c2498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2498tll c2498tlr
noncomputable def c2498trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ccbf3200f8332c0c8c32f0cb332
noncomputable def c2498trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333f00ff0f8003c00cc0f
noncomputable def c2498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2498trl c2498trr
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2498t⟩
theorem c2498tll_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tll.values = true := by
  decide +kernel
theorem c2498tlr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tlr.values = true := by
  decide +kernel
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2498tll c2498tlr (by decide +kernel) c2498tll_closed c2498tlr_closed
theorem c2498trl_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498trl.values = true := by
  decide +kernel
theorem c2498trr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498trr.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2498trl c2498trr (by decide +kernel) c2498trl_closed c2498trr_closed
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 5825875217
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f00f303cccffcc80330ccb3323ccb033
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 5899475217
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd03f70fdcff4c010304cf000c0c30f3c30c1
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc0cf00f303c00ec038f320ccb332fcc8033
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 5909075217
noncomputable def c2501tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x992d9d290026eb674a4000006d99d0000000c8040006a03201000101b66741350096ca804d5975b2a00038003690000000006000006750180000fa80da414a48000201
noncomputable def c2501tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x27a80d4de6a55b3aac304d4000143c135675050f0026000d4dc0005b3a84e9a956cbad58000406438252aaeb65da400000643829a940012c9a6a50000483
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1420177545065) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16ce9d6c92d9cbac025b3a85b2e0009a80c0018000), (unpackWindows 4 3 5 0x2609aa6a50000), c2501t⟩
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tl.values = true := by
  decide +kernel
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tr.values = true := by
  decide +kernel
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1420177545065) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 5931475217
noncomputable def c2502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd33f7cfdcff4c010304cf000c3c30f3c30c1
noncomputable def c2502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc0cf00ff03c03ec0f8f320ccb332fcc8033
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2502t⟩
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tl.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tr.values = true := by
  decide +kernel
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 5953875217
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3c00c100c3c3033c30c1
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f033c03fc0f3ccbf3230c8332ccc8033
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 6165075217
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc100ff4cff00030433c10c3c0ccf0000c00c30303c03cf0
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f3303ccf0fc3ccf03f303c3b0033c30cf0ff3
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 6168275217
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc803fd000c83fc10030433c1003f4cff0333c03cf0303c000300c0c03c300c3c00c01
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf33c3c30cf3303cc00f0c03c3c0fc0fcf0f3333ccf0c33c00ccc033330cf0ff3
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
