import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c2395M : Machine 4 := unpackMachine4 6317969217
noncomputable def c2395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc10c340c1cc04f01c3073303cc0c3000c30300cc0301
noncomputable def c2395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333e03fb03e3f0803e0cf8cc20f080c203370cdc30b3c2
noncomputable def c2395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2395tll c2395tlr
noncomputable def c2395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcf0f33ccc0f333ccc330ccc0330ffb3fec0cf333
noncomputable def c2395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3f30f3c3cc0f003f00f0c3c0cf
noncomputable def c2395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2395trl c2395trr
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2395t⟩
theorem c2395tll_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tll.values = true := by
  decide +kernel
theorem c2395tlr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tlr.values = true := by
  decide +kernel
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2395tll c2395tlr (by decide +kernel) c2395tll_closed c2395tlr_closed
theorem c2395trl_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395trl.values = true := by
  decide +kernel
theorem c2395trr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395trr.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2395trl c2395trr (by decide +kernel) c2395trl_closed c2395trr_closed
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 6318049217
noncomputable def c2396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f04f010c0730103043f0cfc30f000c00f033c0ff0
noncomputable def c2396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e0cfb3c233083c23f0b3fd030b33d3f0433d0ff70c2
noncomputable def c2396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2396tll c2396tlr
noncomputable def c2396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30fcc0f3ccccf33c3cf03330cf3fec3f83fe00cc333
noncomputable def c2396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c30fcc3f00f3fcc00f303cf0f
noncomputable def c2396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2396trl c2396trr
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2396t⟩
theorem c2396tll_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tll.values = true := by
  decide +kernel
theorem c2396tlr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tlr.values = true := by
  decide +kernel
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2396tll c2396tlr (by decide +kernel) c2396tll_closed c2396tlr_closed
theorem c2396trl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396trl.values = true := by
  decide +kernel
theorem c2396trr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396trr.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2396trl c2396trr (by decide +kernel) c2396trl_closed c2396trr_closed
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 6318561337
noncomputable def c2397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03e03fb033f0300c100c000c3030cf2
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2397t⟩
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  decide +kernel
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 6319361237
noncomputable def c2398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03e03fb0330f300c100c000c0330cf2
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2398t⟩
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  decide +kernel
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 6319361277
noncomputable def c2399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb03330cccf200c03cc030403e
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2399t⟩
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  decide +kernel
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 6319361377
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff200f040f320c3c80fcc000c00cf000f3000c1
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ccff30c03c3033003f80cfe300ccc3f3
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 6319361477
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f30ccc0ff3f80fe33fb033f3c80c133c8ffc00c03fcfff003e
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 6319569217
noncomputable def c2402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f34fc10f073c103340c1c30733000c03303cc0cc1
noncomputable def c2402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0fec0f833eccfb3f23fc8cf203cb0f20fc803e
noncomputable def c2402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2402tll c2402tlr
noncomputable def c2402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f303cf0f333cc333cccf033cff803330ccf33
noncomputable def c2402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3f30f3c3cc0f003f00f0c3c0cf
noncomputable def c2402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2402trl c2402trr
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2402t⟩
theorem c2402tll_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tll.values = true := by
  decide +kernel
theorem c2402tlr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tlr.values = true := by
  decide +kernel
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2402tll c2402tlr (by decide +kernel) c2402tll_closed c2402tlr_closed
theorem c2402trl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402trl.values = true := by
  decide +kernel
theorem c2402trr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402trr.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2402trl c2402trr (by decide +kernel) c2402trl_closed c2402trr_closed
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 6319649217
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ec3c8cf2cff4fc10ff40f20f040c1c3073f000c03f03fc33c1
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf003f03330cf3fec3f83fe00cf00f
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 8878881397
noncomputable def c2404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f30cccfe00cfc3330f80f200f8c0c00c000c03040fe
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2404t⟩
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  decide +kernel
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 8877441457
noncomputable def c2405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203070c1330703c00c303000f0c01
noncomputable def c2405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00ccc33003c0fec30803ec0fb0fe
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2405t⟩
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tl.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tr.values = true := by
  decide +kernel
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 8878241457
noncomputable def c2406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f80fe30cc0c100c003c3007002
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2406t⟩
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  decide +kernel
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 8879841457
noncomputable def c2407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80c1c304cc10cf333c00c003cc0f0c01
noncomputable def c2407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30cccf3303c3fec0f80fec3fb3fe
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2407t⟩
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tl.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tr.values = true := by
  decide +kernel
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 8878881597
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f83f200f833e30f033c00c033000f00c1
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cf0ffc3c0cf33ccc0f30ccf3303cfc0f
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 15276809397
noncomputable def c2409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0c100c3c30c030ccd
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2409t⟩
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  decide +kernel
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 15276809597
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fcc3303f83fe33cc0c1333703c00c3c30f0f003e
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 15278257217
noncomputable def c2411tll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x5cb0d00000080653ae5800006343d0865000000050355b4140000008010000000000c2005d2b6800000140d48e9b9d50c61be1d3d8a0030f46580011b9d50c61be1d2b3e0000006000000000000018002192a000000600089e2800c3d1960ca014000000801
noncomputable def c2411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x48e9e861e8d745500a08000000c0248e9c1d50c5643562474a18c370dd0011c1d50c564340044e187a35d1574e16063aa12315c2c480031d74a108e16063aa123142275c0030f588d0010c80000d015523a5600003687d74f57000c3d623400008a18c370dd
noncomputable def c2411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 138175076507202621) c2411tll c2411tlr
noncomputable def c2411trl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x5891d00004d5b380041a000001203001139d50c5f2e9624740000666765891d0f2d05eab923a7a754317cba4eb96000c7541a800008000093236000020f2d053998219400030f2c2a58688000000300800008000001a0e74ada000c3cb0a9eae580031d506a
noncomputable def c2411trr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x44e187968b0748e9e861e5a2c1d23a561879682d3089d7063aa18acdd3d5c18ea862b35891d2862f9bbdd23a56000003e4f0010c861e5a0a0c00432000002a2756d05000018784d23a6600000261b5cb0d000018e90c00008a18be6e9f
noncomputable def c2411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 56859319685488147) c2411trl c2411trr
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 117270061927894018) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 7 0x1d50c431d500031d0c3cb000c3c0000c00000), (unpackWindows 21 3 7 0x91d3d5891d2474e000470e95b474f57044eb9d385811c2c7ab96275cb123a560022770b1204328172c340021956d051940280000800000), c2411t⟩
theorem c2411tll_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tll.values = true := by
  decide +kernel
theorem c2411tlr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlr.values = true := by
  decide +kernel
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 138175076507202621) c2411tll c2411tlr (by decide +kernel) c2411tll_closed c2411tlr_closed
theorem c2411trl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trl.values = true := by
  decide +kernel
theorem c2411trr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trr.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 56859319685488147) c2411trl c2411trr (by decide +kernel) c2411trl_closed c2411trr_closed
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 117270061927894018) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 15279377217
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c3c3003c0001
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03ec034ccd00c80fe
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 15276849257
noncomputable def c2413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0c100c3c300c30ccd
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2413t⟩
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  decide +kernel
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 15276849457
noncomputable def c2414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3f03f803ec0fb0fe33040c1c30433c00c3c30ccf0ccd
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2414t⟩
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  decide +kernel
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 15277017217
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c0fc003e0c3340302003f800c100f0400f0000c0f03003004030d
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 15277177217
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c0fc0302000f800fe00304030d000c0f0300300430cd
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 15277337217
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc303f00308003e003f8030d0c3340c01000c0f030003040302
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 15277817217
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3340f0d0c33400c13ffc00c0100c34fcf03fcc0f0f03f0c000303c0c00c303ccc0f3f0
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0f0fc333f0fccc3c330cccc303f033f80c3e003f80f020ff340302000f83033
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 15278137217
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3430cd0f334030d0300400c103c34f3f03c3c0fcf03ccc000303c0c0fc303fcc0fff0
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc3c3f0ccfc3f330f0cc33330c0fc0cfe030f800fe03c080002030080302000f83033
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 15278297217
noncomputable def c2420tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0f0f03f3c0f330000c0f0303f0c0ff30
noncomputable def c2420tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff343ccd0cf340f0d0300400c100c3430cd
noncomputable def c2420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2420tll c2420tlr
noncomputable def c2420trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cc00fe033f8003e03c0800c2033080c3e
noncomputable def c2420trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3c3f0ccfc3f330f0cc03330cccc303f
noncomputable def c2420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2420trl c2420trr
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2420t⟩
theorem c2420tll_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tll.values = true := by
  decide +kernel
theorem c2420tlr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tlr.values = true := by
  decide +kernel
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2420tll c2420tlr (by decide +kernel) c2420tll_closed c2420tlr_closed
theorem c2420trl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trl.values = true := by
  decide +kernel
theorem c2420trr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trr.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2420trl c2420trr (by decide +kernel) c2420trl_closed c2420trr_closed
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 15278777217
noncomputable def c2421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30d0c33430c1cc304030d0f0073c01000c0f0300300400c1
noncomputable def c2421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fc3033cc0cc303f300f800fe00cc8c332000f8c0fe
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2421t⟩
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tl.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tr.values = true := by
  decide +kernel
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 15278937217
noncomputable def c2422tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x29b0739cd54d6c1ce7356b5ae739cd40a6b9ce735535ae739cd400541ce735000107394a40000ed05110000e7394a5b3a80001800000000060093a80001800000000c80400539ce735
noncomputable def c2422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad98003b5500080001239ad6807684d000801da1354d6807684d0126000ed540a68ed0735535a3b41cd54d6da0e73500156839cd40a6da0e7356b5b6839cd5ad68ed0735
noncomputable def c2422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844354803509) c2422tll c2422tlr
noncomputable def c2422trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156839ae80a6da0e6ba535b0739ae800541ce6ba029b0739ae9ad6c1ce6ba535ae739ae800539ce6ba029ae739ae94d680079a66b5a000123800200079a66b5a001e699ad6b9ce6ba
noncomputable def c2422trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x498000a9f6b660002a7c0448000383029a000db69ad680036da6b520000e0c00500766c2535a01d9b094d68ed06ba6b5b6839ae80a68ed06ba6b5a3b41ae9ad680766c2
noncomputable def c2422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432063370938) c2422trl c2422trr
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1431968941198) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d87685a0e839ce7380018000), (unpackWindows 8 3 5 0x6b66024dad6a9ad029a00280020000), c2422t⟩
theorem c2422tll_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tll.values = true := by
  decide +kernel
theorem c2422tlr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tlr.values = true := by
  decide +kernel
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844354803509) c2422tll c2422tlr (by decide +kernel) c2422tll_closed c2422tlr_closed
theorem c2422trl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trl.values = true := by
  decide +kernel
theorem c2422trr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trr.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432063370938) c2422trl c2422trr (by decide +kernel) c2422trl_closed c2422trr_closed
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1431968941198) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 15279417217
noncomputable def c2423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc340f0d0300400c100f04fcf03cfc0f0f0000c0f030033c0fff0
noncomputable def c2423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc0cfe0c0cc303f03cc8003e0cf343fcd00cc800fe
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2423t⟩
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tl.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tr.values = true := by
  decide +kernel
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 15279737217
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc303f000f803f203fc800fe00cc8030d0c3340c01000c0f030003040cf2
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 15279897217
noncomputable def c2425t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f033cc0ff3003f80ff2000f8303300cc8030d0c3340c01000c0f0300030403f2
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c2425t⟩
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  decide +kernel
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 15276865237
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfb33e00f8ccdf33703e33040c1c307c3000c3030f033cc1
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcf330cccf330ff3fe3ffb0fefcf80fe0ffbffe
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 15276865337
noncomputable def c2427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff33ccc3f0ff833e03f8c333337c0c030400c00c3c30303003e
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2427t⟩
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  decide +kernel
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 15276865357
noncomputable def c2428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fccff30cc0fe0ff8cf300f8c0d3337c0c00c3c30030433e
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2428t⟩
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  decide +kernel
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 15276865377
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03f833e30fbc3e3cf8ccdf337c0c00c3c30030403e
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3ccc3ff0fcc33f0ccffef3f83fefff8cf3
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 15276865397
noncomputable def c2430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fcc3303f83fe33ccccd00fbc0c00c3c30030433e
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2430t⟩
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  decide +kernel
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 15276865437
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf803e0cf8f3e0304ccd00c3c30f0f3ccd
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3ccc3f33fcc330ff8ffefff8cf3
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 15276865497
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe0cf8f3efcf8ccdf337c3c00c3c30030403e
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf330ffc3f30cfc330ff8ffefff8cf3
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 15276865537
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff330fccff0ff8c3300f833e03f8cf3
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 15276865557
noncomputable def c2434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fcc3303f83fe33ccccd00fbc3c00c3c30030433e
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2434t⟩
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  decide +kernel
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 15276865577
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e03f803e0cf8f3e0304ccd00c3c30f0f3ccd
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf330ffc3ffff8c33f3f83fe3ff8cf3
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 15276865597
noncomputable def c2436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fcc3303f83fe33ccccd00fbc3c00c3c30030433e
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2436t⟩
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  decide +kernel
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 15277193217
noncomputable def c2437tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00f3c033f03cfc0ff30000c0f0303f0c030f0
noncomputable def c2437tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f343ccd00f340f0d00304000d0303430cd
noncomputable def c2437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2437tll c2437tlr
noncomputable def c2437trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cc0cfe000cc0c3e003080cc2000f800fe
noncomputable def c2437trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc033f03cfc303f0f0cc0f330fccc3c3f
noncomputable def c2437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2437trl c2437trr
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c2437t⟩
theorem c2437tll_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tll.values = true := by
  decide +kernel
theorem c2437tlr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tlr.values = true := by
  decide +kernel
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2437tll c2437tlr (by decide +kernel) c2437tll_closed c2437tlr_closed
theorem c2437trl_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437trl.values = true := by
  decide +kernel
theorem c2437trr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437trr.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2437trl c2437trr (by decide +kernel) c2437trl_closed c2437trr_closed
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 15277513217
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400c10c33433f0000c0f0300c3c03ff0
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc303f00cfc303303308003e003f80f33
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 15277993217
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f330c0fc00fe03308003e0c0cc03cd0030430cd0f3c000303c0c030f000c0400c2
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 15278153217
noncomputable def c2440tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf00c3c0f0f00f3c0f330000c0f0303f0c0ff30
noncomputable def c2440tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd0f33403cd0cf3400c13cfc03ff03ffc030cd
noncomputable def c2440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c2440tll c2440tlr
noncomputable def c2440trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033030f800fe033f80cc2000080c0200c08003e
noncomputable def c2440trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f00cfc333f03cfc303f0cccc0f330fccc3c3f
noncomputable def c2440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c2440trl c2440trr
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2440t⟩
theorem c2440tll_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tll.values = true := by
  decide +kernel
theorem c2440tlr_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tlr.values = true := by
  decide +kernel
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c2440tll c2440tlr (by decide +kernel) c2440tll_closed c2440tlr_closed
theorem c2440trl_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440trl.values = true := by
  decide +kernel
theorem c2440trr_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440trr.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c2440trl c2440trr (by decide +kernel) c2440trl_closed c2440trr_closed
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 15278313217
noncomputable def c2441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f03ccc303f0c0cc003e003f8033300f3400c10c33430f0000c0f0300f3c00cc2
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c2441t⟩
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441t.values = true := by
  decide +kernel
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 15278793217
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400c10cc343f0d0fcc030f0000c0f0300ccc03cf0
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0f330c0fc0c3f003f8303300f340cf2000f80333
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 15279113217
noncomputable def c2443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf34fff00030430cd0cfc0f3f0000c0f0300c3c03ff0
noncomputable def c2443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc303f00cfc0f3f003f830330ff340cf2000f80f33
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c2443t⟩
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tl.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tr.values = true := by
  decide +kernel
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 15279593217
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33403cd3ffc000c100f0433f03cfc030f0000c0f0300f3c03ff0
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0f330c0fc033f003f80cfe0ff340cf2000f83033
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 15279753217
noncomputable def c2445t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f330c0fc00fe03fc8003e0c0cc0cf20c33403cd0f3c000303c0c030f00030403f2
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2445t⟩
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445t.values = true := by
  decide +kernel
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 15279913217
noncomputable def c2446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c830cd00f343cf0000c0f0300c3c000c1
noncomputable def c2446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0ff30c0fc0f33000f800fe0c0cc03f3
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2446t⟩
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tl.values = true := by
  decide +kernel
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tr.values = true := by
  decide +kernel
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 15278337217
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330ffcfe03f8cfe30cf00233f7cfd0304030f0c3c01f0f403e
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 15279457217
noncomputable def c2448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c1f0f7cf000c3c3033c3c01
noncomputable def c2448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cf0320ff4ffdfff403e
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2448t⟩
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tl.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tr.values = true := by
  decide +kernel
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 15276929277
noncomputable def c2449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0c100c3c300f30cfd
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2449t⟩
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  decide +kernel
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 15276929457
noncomputable def c2450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0c100c3c300ff0cfd
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2450t⟩
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  decide +kernel
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 15276929477
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f30ccc3f33f803e03fbcfe33f7ffc03043fc00c3c303ff3cfd
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 15276945237
noncomputable def c2452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd00f8cc1f304cfdf0300c100c3030f0c30c1
noncomputable def c2452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3330fccffcff8ffe03fb0fe0ffbffe
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2452t⟩
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tl.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tr.values = true := by
  decide +kernel
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 15276945337
noncomputable def c2453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc3fe00f80fe30cfc0c030400c00c3c303030cfd
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2453t⟩
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  decide +kernel
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 15276945357
noncomputable def c2454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fe30ccc3d33f7c0c00c3c30030403e
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2454t⟩
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  decide +kernel
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 15276945377
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f803e30fbc3e0304cfd00c3c30f033cfd
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccfffff8c33f3f83fe3ffbc33
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 15276945397
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc0fe0ff8c330304cfd00c3c30f03003e
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 15276945437
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccfffff83fe3ff8c3300f8cfdf3f7c3c00c3c3003040fe
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 15276945497
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef3f403e03f80c100c3c30f0f0cfd
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcc330ff8ffefffbc33
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 15276945537
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30ccc3f33fc0fe0f04cfd00f83fe
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 15276945557
noncomputable def c2460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc0fe0ff8c330304cfd00c3c30f0f003e
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2460t⟩
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  decide +kernel
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 15276945577
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef3f403e03f80c100c3c30f0f0cfd
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc330ff8ffefff8c3f
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 15276945597
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc0fe0ff8c330304cfd00c3c30f0f003e
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 15276953237
noncomputable def c2463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff30cc0fec3f8c3f33f40c1c30700c00c3c30333003e
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2463t⟩
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  decide +kernel
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 15276953277
noncomputable def c2464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff30cc0fec3f8c3f00fb0c133f4ccc00c3c30030703e
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2464t⟩
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  decide +kernel
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 15276953297
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe03ff830fd303f7c0fd000f8f0ccfc330f030000c330300c33000c1
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc03fff00fc303f0cffcf3f3fcfcc30333fffbfffe0cfccc03f
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 15276953337
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fccf330fccfc3030c3c30ccc3033ff00033f3000c3c30f3c3c0c
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fccf33fccf3f30cc0fe0ff803e33f4ffd0cf8f33
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 15276953377
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe3cfbf3ef0f803e30f833e33f7ccc0307c0c00c3c303333cfd
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcff33ccc33f0ccffef3f83fefffbcf3
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 15276953437
noncomputable def c2468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30cc03e03f8c3f33f7cfc0307c3c00c3c3033f3cfd
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2468t⟩
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  decide +kernel
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 15276953477
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33f7cfd00fbcfc00c3c3033f00c1
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fc3ff3fffc3333fbcfe30ccc3f
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 15276953497
noncomputable def c2470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fc0fe30cfc3ff3f40c133f4cfc00c3c30f3f003e
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2470t⟩
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  decide +kernel
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 15276953537
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fccff0ffc3fe33f403e03f8c33
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 15276953577
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f8cfdf3f403e33f3cfc00c3c30f0f00c1
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ccc3f0ff8ffefffbc3f
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 15276953597
noncomputable def c2473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0fe30ccc3f0304cfd00c3c3033f003e
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2473t⟩
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  decide +kernel
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 16557825217
noncomputable def c2474tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334f00dfc03430cd3c007f001000c0f030fc0c000c1
noncomputable def c2474tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33e00cf8333e3ccf8f03ef0008003e0c0fbf03e
noncomputable def c2474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2474tll c2474tlr
noncomputable def c2474trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0333cffbf3fe0c0cc03fe0c3f8f0fefc3f833fe
noncomputable def c2474trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0fc30ff3c3fc303f0c3ccf0f3fc3ccf03f
noncomputable def c2474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c2474trl c2474trr
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2474t⟩
theorem c2474tll_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tll.values = true := by
  decide +kernel
theorem c2474tlr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tlr.values = true := by
  decide +kernel
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2474tll c2474tlr (by decide +kernel) c2474tll_closed c2474tlr_closed
theorem c2474trl_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474trl.values = true := by
  decide +kernel
theorem c2474trr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474trr.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c2474trl c2474trr (by decide +kernel) c2474trl_closed c2474trr_closed
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 16557833217
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c002cc30430cdcc33400c1000c0f0303c00430c1
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0c0ff303f00cfc3033300f800fe303fb3033
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 16557905217
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf800fefc3f430fd3c3f7c0023c0f7f00100307f030000c0f0303c007f03d
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff03f0c0fcf03f0c3fcf3fefcff803fe3c3fbf0fe0cff83033
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 16557913217
noncomputable def c2477t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f00ffc003e003f830330030430fd000c0f0303c007c002
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2477t⟩
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477t.values = true := by
  decide +kernel
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 16558241217
noncomputable def c2478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff3f8c33f0cc03e03f80c100c3c01c008cfe
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2478t⟩
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  decide +kernel
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 16558625217
noncomputable def c2479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd03070c1f034ff0ffc0cf000c0c30f3c3c01
noncomputable def c2479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fb3323ccbf32ff370320f373cd3f34332
noncomputable def c2479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2479tll c2479tlr
noncomputable def c2479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffef3f83fecff80fec3f8f3e0cfb33efcf8cfe
noncomputable def c2479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3fcfff3f0cccf3f3ccc3f
noncomputable def c2479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2479trl c2479trr
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2479t⟩
theorem c2479tll_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tll.values = true := by
  decide +kernel
theorem c2479tlr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tlr.values = true := by
  decide +kernel
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2479tll c2479tlr (by decide +kernel) c2479tll_closed c2479tlr_closed
theorem c2479trl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trl.values = true := by
  decide +kernel
theorem c2479trr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trr.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2479trl c2479trr (by decide +kernel) c2479trl_closed c2479trr_closed
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 16558633217
noncomputable def c2480tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfef03fbc032000fbc03e00307f0c1000c330303c007c0cd
noncomputable def c2480tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff3330c0ff303f0c0cf3033cf3f8fcfeff3f8f333
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2480t⟩
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tl.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tr.values = true := by
  decide +kernel
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 16558697217
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30f0070c1
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03e03f70fdc0c80fe
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 16558713217
noncomputable def c2482t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fcf3ff0c0cc00fe0fff8f3f3f00cbc0fdfc3f4f001000c3303000304003e
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c2482t⟩
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482t.values = true := by
  decide +kernel
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 16559425217
noncomputable def c2483tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd3cf37f00d3c337f0cd3c007f001000c0f0f0fc3c000c1
noncomputable def c2483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3effcfbf33e03cf83f3efc0f8333ef00c8003e3c0f8f33e
noncomputable def c2483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c2483tll c2483tlr
noncomputable def c2483trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033fc0cc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c2483trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffcf0fffc3fc33fffcfcc303ffc3cc33f33cfcff03f
noncomputable def c2483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c2483trl c2483trr
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2483t⟩
theorem c2483tll_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tll.values = true := by
  decide +kernel
theorem c2483tlr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tlr.values = true := by
  decide +kernel
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c2483tll c2483tlr (by decide +kernel) c2483tll_closed c2483tlr_closed
theorem c2483trl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483trl.values = true := by
  decide +kernel
theorem c2483trr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483trr.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c2483trl c2483trr (by decide +kernel) c2483trl_closed c2483trr_closed
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 16559433217
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3733c10cf3400c1000c0f0f03c00433c1
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cff303f03cfc3033000f800fe303f8303f
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 16559465217
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc3330fccfe00f80fef3fbffd0ff4ffdf00403033c3cf00307032
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 16559505217
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c83f23ff7cfd0ff7ffd0f07c010307cf000c0cf00fc3c3d
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fcffefffbcfe03f8cfe0ff8c33
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 16559513217
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfdf0f4cfd0ff7c010307cf000c0cf00fc03c1
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc330fcc0fe0fc803e0ff8c3f
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 16559689217
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbcc1f03703203070c100c3030f004cc1
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe30ccc3f0ffb3fec0f80fec3f8ffe
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 16559849217
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fbcc1f03703203070c100c3030f004cc1
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf3f3ccc3f3ffbffec3f83fecff8c33
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 17837761257
noncomputable def c2490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3f8c33c0fbc0200f80fe33040c1c304c0c00c3030c004002
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2490t⟩
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  decide +kernel
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 17837761297
noncomputable def c2491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02330bf0c0307c02f03030c00c03303030f0c
noncomputable def c2491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0ffbf3e03f8cfe00fbc3e0f08fc2ff0833e
noncomputable def c2491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2491tll c2491tlr
noncomputable def c2491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3303cf0f3f0cf333fffb03330ccf33
noncomputable def c2491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff30ffc3fcfccff3ffccf3f
noncomputable def c2491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2491trl c2491trr
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2491t⟩
theorem c2491tll_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tll.values = true := by
  decide +kernel
theorem c2491tlr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tlr.values = true := by
  decide +kernel
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2491tll c2491tlr (by decide +kernel) c2491tll_closed c2491tlr_closed
theorem c2491trl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491trl.values = true := by
  decide +kernel
theorem c2491trr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491trr.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2491trl c2491trr (by decide +kernel) c2491trl_closed c2491trr_closed
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 17837761337
noncomputable def c2492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0c100c000c3033c02
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2492t⟩
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  decide +kernel
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 17837761377
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cfc0200c0c0c030403e
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 17837761397
noncomputable def c2494tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc023c33f0c0304c0c00c03300033c0c
noncomputable def c2494tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef0f833efcfbcc23c0bf02030803e
noncomputable def c2494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2494tll c2494tlr
noncomputable def c2494trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333ccfffef3f83fe3ff8033
noncomputable def c2494trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33ffc3ff3cc03f30fcf3f
noncomputable def c2494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2494trl c2494trr
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2494t⟩
theorem c2494tll_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tll.values = true := by
  decide +kernel
theorem c2494tlr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tlr.values = true := by
  decide +kernel
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2494tll c2494tlr (by decide +kernel) c2494tll_closed c2494tlr_closed
theorem c2494trl_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494trl.values = true := by
  decide +kernel
theorem c2494trr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494trr.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2494trl c2494trr (by decide +kernel) c2494trl_closed c2494trr_closed
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 17837761537
noncomputable def c2495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00803e0304ffcfff03c1f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c2495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffffe30cfcfe03f8cfe0ffbc33
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2495t⟩
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495tl.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495tr.values = true := by
  decide +kernel
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 17837761577
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cfc0200c0c3c030403e
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 17837761597
noncomputable def c2497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe00f8c3ef0f80c100c0c3cf0f3c02
noncomputable def c2497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ff3f8c33f0cfc3f
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2497t⟩
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tl.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tr.values = true := by
  decide +kernel
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 17838625217
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80fef0f833e3cfbccdf0c80c100c3c30333403e
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3ccc3ff0fcc33f0ccffef3f83fefff8cf3
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 17838697217
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc3e3ff7ffdf0c8cfdf3f40c100c3c300f043fd
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cc3fe33fbcfefff8c3f
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 17838705217
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f803ef0f80fe33f7cfd00c3c300307c32
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcc330ff8ffefffbc33
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 17838713217
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3ff3f8c33f0fc0fef0c803e33f4030f0c00c1f3f4cfe
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 17839361337
noncomputable def c2502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f0c3333cccf03030c00c000c3030f0c
noncomputable def c2502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3e0cfbf3ef3cbff20307c32fcc803e
noncomputable def c2502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2502tll c2502tlr
noncomputable def c2502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf3fff8c33f3f83fe3ffbc33
noncomputable def c2502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c2502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2502trl c2502trr
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2502t⟩
theorem c2502tll_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tll.values = true := by
  decide +kernel
theorem c2502tlr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tlr.values = true := by
  decide +kernel
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2502tll c2502tlr (by decide +kernel) c2502tll_closed c2502tlr_closed
theorem c2502trl_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502trl.values = true := by
  decide +kernel
theorem c2502trr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502trr.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2502trl c2502trr (by decide +kernel) c2502trl_closed c2502trr_closed
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 17839361377
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe0cf8f3efcfbc3200fbccc00c0ccc0307c3e
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf330ffc3f30cfc330ff8ffefff8cf3
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 17839361397
noncomputable def c2504tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fccbfcc03043c1f3303cc00c03f03330fcc
noncomputable def c2504tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833efcf80feffc803e33cbcf23fcbc3e
noncomputable def c2504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2504tll c2504tlr
noncomputable def c2504trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf330cfc330ff8ffefff8333
noncomputable def c2504trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3fffccc3ff0fff3f
noncomputable def c2504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2504trl c2504trr
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2504t⟩
theorem c2504tll_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tll.values = true := by
  decide +kernel
theorem c2504tlr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tlr.values = true := by
  decide +kernel
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2504tll c2504tlr (by decide +kernel) c2504tll_closed c2504tlr_closed
theorem c2504trl_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504trl.values = true := by
  decide +kernel
theorem c2504trr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504trr.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2504trl c2504trr (by decide +kernel) c2504trl_closed c2504trr_closed
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 17839361537
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc3e03043c1f0c83fc3ff0cfc00c03f0f3f3ffc
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cc3fe33fbcfefff8c3f
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 17839361577
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe00fbc3e03f80c100c0cfcf3f3c32
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcc330ff8ffefffbc33
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 17839361597
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffcfe30cfc3f03fbc3200fbcfc00c0cfc0304cfe
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 21677121377
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cc30200c00cc030403e
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 21678721377
noncomputable def c2509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cc1f3040c100c00ccc3330c1
noncomputable def c2509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cf03e3ccbf3200f80fe
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2509t⟩
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tl.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tr.values = true := by
  decide +kernel
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 21678881397
noncomputable def c2510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04fcc0304ccc00c00f003303cc
noncomputable def c2510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff8cfe0ff8f3e00f8c3e0cf80fe
noncomputable def c2510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2510tll c2510tlr
noncomputable def c2510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff33f0cc3333ccccf3
noncomputable def c2510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2510trl c2510trr
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2510t⟩
theorem c2510tll_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tll.values = true := by
  decide +kernel
theorem c2510tlr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tlr.values = true := by
  decide +kernel
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2510tll c2510tlr (by decide +kernel) c2510tll_closed c2510tlr_closed
theorem c2510trl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510trl.values = true := by
  decide +kernel
theorem c2510trr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510trr.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2510trl c2510trr (by decide +kernel) c2510trl_closed c2510trr_closed
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 21676865437
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf337ffc0ff0ffc03040fc33f0c3c00c3c30f0f3cfc
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcf330cccf330fc3fe3ffbf3e0cf8f3e03fbffe
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 21676873437
noncomputable def c2512tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c2512tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc03043fc03f0cfcf3f0ffc
noncomputable def c2512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2512tll c2512tlr
noncomputable def c2512trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fe0ff803ef334fcdff3433e
noncomputable def c2512trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffff3f33fc33f33ccff330fcf3f
noncomputable def c2512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2512trl c2512trr
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2512t⟩
theorem c2512tll_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tll.values = true := by
  decide +kernel
theorem c2512tlr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tlr.values = true := by
  decide +kernel
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2512tll c2512tlr (by decide +kernel) c2512tll_closed c2512tlr_closed
theorem c2512trl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512trl.values = true := by
  decide +kernel
theorem c2512trr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512trr.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2512trl c2512trr (by decide +kernel) c2512trl_closed c2512trr_closed
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 21676945437
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3330fccff0ff8ffef3f403e03fbffe
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 21676953437
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3f33fc3ff03f83fe33f7cfd00f8c33
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 21678881597
noncomputable def c2515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03f80c10f043f233f03fc00c03f003f0ffc
noncomputable def c2515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f0ff8ffe30cfc3f
noncomputable def c2515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2515tl c2515tr
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2515t⟩
theorem c2515tl_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tl.values = true := by
  decide +kernel
theorem c2515tr_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tr.values = true := by
  decide +kernel
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2515tl c2515tr (by decide +kernel) c2515tl_closed c2515tr_closed
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 25518561277
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff80fec3f803e3fcbff2c0f83f203070c13f300303333cccff333f2
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0ffcc3f3fcfff30fccffefff8c33cfcc0ff
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 25518561477
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfefffbc3e03f8cfe03043f200c0cfc3ff003e
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 2543361257
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c3c000c00c303003c0001
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc33303c0cfc0f80fe3f0403200fb0fe
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 2543361277
noncomputable def c2519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c000c00c303003c00c1
noncomputable def c2519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0fe00c803ec0fb0fe
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2519t⟩
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tl.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tr.values = true := by
  decide +kernel
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 2543361357
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f0700103070c1c3c000c00c303003c0001
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc33303c0cfc0f80fe3f0403200fb0fe
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 2542241457
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c003c3007002
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 2543681457
noncomputable def c2522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf033f0cfcff803e0ff8c33c0c80c1c30703c00c003c3004cf2
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2522t⟩
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  decide +kernel
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 2540801537
noncomputable def c2523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133070f000c303003c003c
noncomputable def c2523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0fe3f0403ec0fb0fe
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2523t⟩
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tl.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tr.values = true := by
  decide +kernel
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 2541761577
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3083fc030433c00c033000f00fc
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300f833e30cccf3
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 2543361577
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3040fc130ff00ffc33ff0c03c303f00ff0000c003f0000f003fc
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0c0cc00cf0c33c003e00ff80ff20c3c833f20ffc80ffe
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 2543521577
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c100c303000f30c1
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0fec3c803ec0fb0fe
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 3823425217
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd00f0433c1ccf04c001000c000f0303c000c1
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c300fcc03cc0fec00c8003e003f83033
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 3820889297
noncomputable def c2528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfc0ccc3333cc03d03f4c0c00c0c30030403e
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2528t⟩
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  decide +kernel
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
