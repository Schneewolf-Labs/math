import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c2385M : Machine 4 := unpackMachine4 15397585437
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3f00c1f0f7c3c00c0c30f0c0cfc
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff8ffefff8cfef3f43f200fbcfe
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 15397585537
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c1f3f03fc3ff3c3c03f03f000c0c3030f0cfc
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f83fe3ff83f200fbcfdf0f40fdfff40fe
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 15397585557
noncomputable def c2387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f7ffc0307c3d33f3cfc00c0c30f0f0ffc
noncomputable def c2387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3fe3ff8cff0fc803e0ff4ffdfff4cfe
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2387t⟩
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tl.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tr.values = true := by
  decide +kernel
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 15397585577
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f200f8cfe0307c3d00c0c30f0f00fd
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 15397585597
noncomputable def c2389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f200f8cfe0307c3d00c0c30f0f00fd
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2389t⟩
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  decide +kernel
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 16677585237
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f4cccf333c3000c0c30c0300c1
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffe00fbc3ecfc8ff2ffc83fe
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 16677585277
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43f203f70fd33f7ccc0307c3000c0c3033330c1
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffec0fbc3e3fcbff200f83fe
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 16677585337
noncomputable def c2392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c2392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330f0c3033c0c0c33f0c
noncomputable def c2392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c2392tll c2392tlr
noncomputable def c2392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3ff7ffd0fcbcfd03040fd33f43fd
noncomputable def c2392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33fc3fe0cfbf3ef3f8ffe
noncomputable def c2392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2392trl c2392trr
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2392t⟩
theorem c2392tll_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tll.values = true := by
  decide +kernel
theorem c2392tlr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tlr.values = true := by
  decide +kernel
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c2392tll c2392tlr (by decide +kernel) c2392tll_closed c2392tlr_closed
theorem c2392trl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392trl.values = true := by
  decide +kernel
theorem c2392trr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392trr.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2392trl c2392trr (by decide +kernel) c2392trl_closed c2392trr_closed
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 16677585377
noncomputable def c2393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40fd33f7fccf330fcc0307c0c3fc3ff033c003030c3c30f3c0ccc
noncomputable def c2393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cff0ffbf3ef3f8ffe0cf8c3ef0f83f23ff7ffd00f8f3e
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2393t⟩
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tl.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tr.values = true := by
  decide +kernel
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 16677585437
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7cfc0307c3c00c0c30f0c0cfc
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcffefffbc3ef3f43f200f83fe
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 16677585477
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcffefffbc3e0fc803e0ff8cfd03040fd33f003030c3c30f3f3cfd
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 16677585537
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03043fc33f3cfc3ff0c3cf0f3c3000c0c300fc00fc
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffef3f83fefff803ef0fbcfd03f4cfd0fc80fe
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 16677585557
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00c103f4cfcf3f3c3000c0c30f0f0ffc
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe3ffbffe00fbc3e3ff7ffd0fcbcfe
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 16677585577
noncomputable def c2398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcffefffbc3e0fc803e0ff8cfd03040fd33f003030c3c30f3f3cfd
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2398t⟩
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  decide +kernel
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 16677585597
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0fc80c103f4cfdf0f0cfc00c0c30f0c3cfc
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0ff8ffef0f8cfef3fbffe
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 18021585217
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3307cc103f40c100c303030c30c1
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fc03ecfc8ff2ffcb03e
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 18085585217
noncomputable def c2401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203f70fd00c80c100c0c30c0070c1
noncomputable def c2401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc033fcbff200fbc03
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2401t⟩
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tl.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tr.values = true := by
  decide +kernel
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 18149585217
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0fdc0cb0c100c0c3003040fd
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc033fcbff200fbc03
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 18725585217
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203f70fdc0c80c100c0c30f0070c1
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc333fcbff200fbc33
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 18789585217
noncomputable def c2404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03ef0cfc3f03f7c3200c0c3003043f2
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2404t⟩
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  decide +kernel
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 20517585297
noncomputable def c2405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff40fc1003f43fcc0cf300fcc0030430cc03fc03ff000fc000300c0c030f00cfc003cc
noncomputable def c2405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff03ffccfff30ffc30ff00ffc33ff003fc0ffe300fc003e00fc80ff200ff8c0ff
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2405t⟩
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tl.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tr.values = true := by
  decide +kernel
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 20517585357
noncomputable def c2406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc03e03c83f230fc30103040cc00c0c300f300fd
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2406t⟩
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  decide +kernel
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 23077585277
noncomputable def c2407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80fdc3f43f2f3300c100c0c3033330c1
noncomputable def c2407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fc3feffc803ec0fb3fe
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2407t⟩
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tl.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tr.values = true := by
  decide +kernel
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 23077585477
noncomputable def c2408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcffefffbc3e0fc803e0ff8cfd03040fd33f003030c3c30f3f3cfd
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2408t⟩
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  decide +kernel
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 24741585217
noncomputable def c2409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc33e0fc803e0f0c0fd3fc00c13cc003030c033033c03fd
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2409t⟩
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  decide +kernel
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 2597905297
noncomputable def c2410tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c1c0000e3400200039a5011353d570000000032010001368c8040448073834011355ce0d00000e6d1800000000060004480001800000b9b460004480f55c0
noncomputable def c2410tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x898000374f22607aadd3c00055736922260001eae88981ea7aba000839b52380022e6d48e4c1c03d4eb530754f53ad000800012380000073692
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 569031077) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x153d407ad57300e6b9b47369eab3d4e001c0018000), (unpackWindows 4 3 5 0x226002240020000), c2410t⟩
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tl.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tr.values = true := by
  decide +kernel
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 569031077) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 3877905297
noncomputable def c2411tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10e38cd2e0043807172c010f34c5cb00000e2b180000000006000438000180730e0000600000262b180
noncomputable def c2411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b98000e27400045632010008000e275cc3cd3174c010e98cd2e1cc3a6334b8730e01c5d300000003201
noncomputable def c2411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1976639370424) c2411tll c2411tlr
noncomputable def c2411trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b9838cce980000071592000134c56480020e2b38e3b9919a6274002000038e3b980000e38002262b38e
noncomputable def c2411trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x61dd19a591d877000364721dd19a591d8774d319b221dc01c66c987700719b221dd34c66c88770003647
noncomputable def c2411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023852884902) c2411trl c2411trr
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 610703517) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x26331c6734c4038a62b1c5719a40018000), (unpackWindows 7 3 5 0xc3b88771dcc730e021c0020000), c2411t⟩
theorem c2411tll_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tll.values = true := by
  decide +kernel
theorem c2411tlr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlr.values = true := by
  decide +kernel
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1976639370424) c2411tll c2411tlr (by decide +kernel) c2411tll_closed c2411tlr_closed
theorem c2411trl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trl.values = true := by
  decide +kernel
theorem c2411trr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trr.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023852884902) c2411trl c2411trr (by decide +kernel) c2411trl_closed c2411trr_closed
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 610703517) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 7717905297
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1003f43fcc0f33033cc003043f3003fc03c30000c030300ccc030cc
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf30c3ccf0f3333c0ffe3003c0c3e00fc8003e00ff8cc0f
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 8997905297
noncomputable def c2413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfd003040fc10cc043fcc0c0043f010c3300ff00ffc030f0000c030300cfc033cc
noncomputable def c2413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf3003c03fe03ff8c0cf33fc8c3f203fc8c0f203ff4c03200fc8003e
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2413t⟩
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tl.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tr.values = true := by
  decide +kernel
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 16677905297
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5da32010008000ee9532d800375c7630001f15318c0007c540000000c8065b70007c2c011201de4d2514800018000000000600044800018000003bb46036ec0007c54
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x318c0000a9f2264000e37f6ec0000a9f226401df71a5b7000058f76300002a7d328800048e00083bb523b18a8000382db960000e09d8a8000382000800012380000077692
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316541709221) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bb40018000), (unpackWindows 10 3 5 0x132de3187631b760899265196dc02240020000), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316541709221) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 20517905297
noncomputable def c2415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f0430cc0cf303fcc0cfc00ff0000c030300c3c03ff0
noncomputable def c2415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc0ffe300fcc0ff03fc8003e00ff40ffd00fc803fe
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2415t⟩
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tl.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tr.values = true := by
  decide +kernel
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 23077905297
noncomputable def c2416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f200fc80fc10ff3000c1003f403cc0cf300ff0000c030300c3300fcc
noncomputable def c2416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff303fc03ff30ffc0ffe300fc003e03fc83ff200ff800ff
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2416t⟩
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tl.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tr.values = true := by
  decide +kernel
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 2597905497
noncomputable def c2417tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ae80001e7400000032010001768c805338000038d011207e56b004480779b400000000600044800018000003bb460004480f95cc
noncomputable def c2417tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x895800fa672256003f348899800385f2256001e99c00000776924ae80001ef4002000048e00083bb52388998007cc2
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536886181) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3b800f1dda001c0018000), (unpackWindows 5 3 5 0x1133225602240020000), c2417t⟩
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tl.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tr.values = true := by
  decide +kernel
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536886181) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 10277905497
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1003f43ffc0c3f033fc00304f3f003fc0f030000c030303c3c0fff0
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf00f00ff80ffe3c33c303e0ccf803f20cff43ffd000f83f3e
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 16677905497
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5da32010008000ee9533d80037dc7e72001f35339c8007cd40000000c8067b78007cac011201de6d2714800018000000000600044800018000003bb46036fc8007cd4
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x339c8000a9f2266000e37f6fc8000a9f226601df71a7b7800058f7e720002a7d338800048e00083bb523b39a8000382dbd60000e09f9a8000382000800012380000077692
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320836676517) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bb40018000), (unpackWindows 10 3 5 0x133de7397e73b7e4899a6719ede02240020000), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320836676517) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 20517905497
noncomputable def c2420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f043ffc0030430fc000c0303003fc033fc
noncomputable def c2420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffc0ffe00fc8003e00ff8f03f
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2420t⟩
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tl.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tr.values = true := by
  decide +kernel
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 21797905497
noncomputable def c2421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400c103f0400fd0c3f033fc000c0303003fc03ffc
noncomputable def c2421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff3c0fcf0ff3cffc03fe0fff403f2000f80ffe
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2421t⟩
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tl.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tr.values = true := by
  decide +kernel
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 16677905597
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd03f4cfd0304ffcfff03c133f0c3cf0f3c3000c0c300fc3cfc
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe03ffcff0ff8cfef3fbc3e00f8c3e03f8ffe
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 1318065297
noncomputable def c2423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f043fc1303040fc1c3f0730cc003043030000c300300c33300c1
noncomputable def c2423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003f003e00ffb03fec0fc8c3f2003f700fd00fc8003e
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2423t⟩
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tl.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tr.values = true := by
  decide +kernel
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 2598065297
noncomputable def c2424tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfc10ff0700c103f070fc1cc3330001000c030300c33000c1
noncomputable def c2424tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003c003e00ffb03fe00fcb03f2003f700fd000c8c3f2
noncomputable def c2424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c2424tl c2424tr
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2424t⟩
theorem c2424tl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tl.values = true := by
  decide +kernel
theorem c2424tr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tr.values = true := by
  decide +kernel
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c2424tl c2424tr (by decide +kernel) c2424tl_closed c2424tr_closed
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 3878065297
noncomputable def c2425tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff073fc103f070fc133f0400c1c030430cc000c03030cc330c0c1
noncomputable def c2425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003f003e00ffb03fec0fc8c3f2c03f7003200fc8003e
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2425t⟩
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tl.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tr.values = true := by
  decide +kernel
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 7718065297
noncomputable def c2426t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c03f2000f803fe003040fc1000c030300c33000fd
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2426t⟩
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426t.values = true := by
  decide +kernel
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 8998065297
noncomputable def c2427tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26c980196290008000ee74049801962900003bbc8066c9beef85c0000000c8040003eef2019b263bbe1726c9800385c01263bbe1726c980001800000000060004380001800126000e170049beef85c
noncomputable def c2427tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x24d83bbef359360eefbcd64d8000ef366c9bef454124d8000ef340020eefbcd9b263bd15066c9800854101263bd15066c9bef96299b263be58a4049bef962901260021504049bef4541
noncomputable def c2427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19745707561) c2427tll c2427tlr
noncomputable def c2427trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x977de6f89350077cd29b2777ddeca6c980777b2012777ddec800200779be64d400032880005df779224d40003288002000038e24d8fbbef359363eefbcd000001dde4804980777b2
noncomputable def c2427trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x24e177de8fd9385df7a3f24e001de8fc938000040f64e0000103d9380077a3f24d977de79893600779e664d801de79893600009e624d577df3499355df7cd264d800027999365df79e6
noncomputable def c2427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732214488274) c2427trl c2427trr
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 602864589) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2efb80777dde3bbc0018000), (unpackWindows 6 3 5 0x26c9809364d849b00020000), c2427t⟩
theorem c2427tll_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tll.values = true := by
  decide +kernel
theorem c2427tlr_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tlr.values = true := by
  decide +kernel
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19745707561) c2427tll c2427tlr (by decide +kernel) c2427tll_closed c2427tlr_closed
theorem c2427trl_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427trl.values = true := by
  decide +kernel
theorem c2427trr_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427trr.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732214488274) c2427trl c2427trr (by decide +kernel) c2427trl_closed c2427trr_closed
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 602864589) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 10278065297
noncomputable def c2428t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe3003c303200fc8003e003040fc1000c030300c33000fd
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2428t⟩
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428t.values = true := by
  decide +kernel
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 14118065297
noncomputable def c2429tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ba63badd70048aeeb7548ba6000dd726e9800375c9b92000060004880037540000000060004380001808b9200006000488eeb754
noncomputable def c2429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8bbaeb149170003ba574dc000ee940020eebac500003ab48040002ead2018ba6bbadd726e9aeeb75c0000000c8040020003a9d
noncomputable def c2429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2674035439452) c2429tll c2429tlr
noncomputable def c2429trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ba601dd6e800200758b6000975d62d804880775ba00080000e38000007569274dc3baef349172eebbcd74dcbbaef340005d75692
noncomputable def c2429trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d375d779af245c01de6bdd3700779af245d75de6bc917000048f012375dd6ea2e9dd775ba9ba775dd6e9d37000048f
noncomputable def c2429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2674020283834) c2429trl c2429trr
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 624664951757) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaee01deeba80755dd63bac0018000), (unpackWindows 7 3 5 0x1374e2e9809174dc48b80020000), c2429t⟩
theorem c2429tll_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tll.values = true := by
  decide +kernel
theorem c2429tlr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tlr.values = true := by
  decide +kernel
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2674035439452) c2429tll c2429tlr (by decide +kernel) c2429tll_closed c2429tlr_closed
theorem c2429trl_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429trl.values = true := by
  decide +kernel
theorem c2429trr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429trr.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2674020283834) c2429trl c2429trr (by decide +kernel) c2429trl_closed c2429trr_closed
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 624664951757) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 15398065297
noncomputable def c2430tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f2f8f71954fcbeddb6552f2fc7ad954fcbf1eb6553f2f80039540000000060004480001805bae0000602f2fb76d954
noncomputable def c2430tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xddc4804000000320100003dc4806f258000201012e000e5b004bb76d96c012f1eb65b3f258000201
noncomputable def c2430tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4342093912404) c2430tlll c2430tllr
noncomputable def c2430tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfcb2000ebb4002376dddd00091eb77765f90f71eadfc96001dc440020003da525e43dc7ab64b70003ddd
noncomputable def c2430tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25e51eb77f4979376ddfd97e4ddb77f6f2c8f71af5fcb2ddb6bb6f2cc7adaedfcb31eb6bb7f2c8f71af5
noncomputable def c2430tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3241818905325) c2430tlrl c2430tlrr
noncomputable def c2430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239881766673) c2430tll c2430tlr
noncomputable def c2430trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2007bbc692dc0002e7af25807b8bafc9601ee2e80006dbb89292c80000e08002000048e000001ee24800075bb892
noncomputable def c2430trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12fb8f5b2af2ff5bb6cafcbfd6edb2bf2fedbb6ca0009d6eef1804bedbb6cabcbfb6edb2804bf5bb6ca
noncomputable def c2430trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 651934662) c2430trll c2430trlr
noncomputable def c2430trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x97e5b8d7f9a5f975b5fe625e5b8d7f9a5f96db5fe6fcbfb8f5b2a5f90075fe625e5b6d7f9897975b5fe6
noncomputable def c2430trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x97e401ef31c9796e3dcb797e5b8f72dc97975bbcb797e4000163c9796dbbcb797e5b6ef2de5f975bbcb7
noncomputable def c2430trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 650955982223) c2430trrl c2430trrr
noncomputable def c2430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3242681685706) c2430trl c2430trr
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2609536228861) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6e3deb77b6ec03d8f718f5addb40018000), (unpackWindows 10 3 5 0x3f2fde5f012f2fc8979496efc97792c0020000), c2430t⟩
theorem c2430tlll_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tlll.values = true := by
  decide +kernel
theorem c2430tllr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tllr.values = true := by
  decide +kernel
theorem c2430tll_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4342093912404) c2430tlll c2430tllr (by decide +kernel) c2430tlll_closed c2430tllr_closed
theorem c2430tlrl_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tlrl.values = true := by
  decide +kernel
theorem c2430tlrr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tlrr.values = true := by
  decide +kernel
theorem c2430tlr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3241818905325) c2430tlrl c2430tlrr (by decide +kernel) c2430tlrl_closed c2430tlrr_closed
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239881766673) c2430tll c2430tlr (by decide +kernel) c2430tll_closed c2430tlr_closed
theorem c2430trll_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430trll.values = true := by
  decide +kernel
theorem c2430trlr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430trlr.values = true := by
  decide +kernel
theorem c2430trl_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 651934662) c2430trll c2430trlr (by decide +kernel) c2430trll_closed c2430trlr_closed
theorem c2430trrl_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430trrl.values = true := by
  decide +kernel
theorem c2430trrr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430trrr.values = true := by
  decide +kernel
theorem c2430trr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 650955982223) c2430trrl c2430trrr (by decide +kernel) c2430trrl_closed c2430trrr_closed
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3242681685706) c2430trl c2430trr (by decide +kernel) c2430trl_closed c2430trr_closed
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2609536228861) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 20518065297
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc1003f433cc0ff3000c10cfc03ff0000c030300c3c030cc
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff000f803fe03ff403f203fc80ffe
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 21798065297
noncomputable def c2432tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbaaedab5d5000000032010122dab5d522ab8ead754baae3ab5d522abb6ad754baae000dd5004880037548aae000dd522ab8000180000000006000438000180baae00006000488ead754
noncomputable def c2432tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20eadac50008dab6b162abb6b3539baae3acd4e4048b6b3539baaedacd4e6eab800953901223acd4e404880095390000dab48040020003a9d8aae00254e62ab8eb3539
noncomputable def c2432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15389185) c2432tll c2432tlr
noncomputable def c2432trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbaae01d5aa8048d5b56aa012201d5aa89150000ba655d40002e9a2ab80756aa000001d5a4957536adadd00080000e395750eadadd55d4000eb749150eadadd2454dab6b7400055b5692
noncomputable def c2432trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x91755b59b755dd56d66dc91700759b7245c000123d577000048f55dc01d66dd5750075bce245556d6f3800255b58b6baaf56d5aa800200758b6245401d6f3957555b5bce
noncomputable def c2432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382588761770) c2432trl c2432trr
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 624112450269) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ada80756d5a3ab40018000), (unpackWindows 7 3 5 0x1755e2ab809155d448a80020000), c2432t⟩
theorem c2432tll_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tll.values = true := by
  decide +kernel
theorem c2432tlr_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tlr.values = true := by
  decide +kernel
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15389185) c2432tll c2432tlr (by decide +kernel) c2432tll_closed c2432tlr_closed
theorem c2432trl_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432trl.values = true := by
  decide +kernel
theorem c2432trr_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432trr.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382588761770) c2432trl c2432trr (by decide +kernel) c2432trl_closed c2432trr_closed
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 624112450269) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 23078065297
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd0c3c80fc1003f403fd0cf303fcc000c030300c33000c1
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff000f803fe0cfc80ff20ffc80ffe
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 2) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 2) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 2) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 1318065497
noncomputable def c2434tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24f96d7b7acbbe5b5edeb2ef9357b7ac012e3ab5eb24f9357b7ac012ed5edeb24f4000018093e43ab5eb1f8380001800000000060004380001808bd00000602ef90ead7ac
noncomputable def c2434tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24f90ead5bdbbe43ab56f5f278003c2193f0000ea749178003c2101223ab56f40000ead2010008000ea76ef900037d40122000df524f900037d40000000c8062fc0003a9d
noncomputable def c2434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20381677484) c2434tll c2434tlr
noncomputable def c2434trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f27d5abdca25df56af72800200758b693f00000e380000075692000956aef1804bed7b5bd00080000e3a4f96d7b5bdbbe4d5ed6f404bb57b5bdbbe5b5ed6f62fc000038e
noncomputable def c2434trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c9ebdae5bc977af6b96f25de01d64ddf27d5ab96f25df56ae5bc917800040f7c9e000103c91780756e225debdaf7280022f6bbde7c9e01d5b89f278075937
noncomputable def c2434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2140956704202) c2434trl c2434trr
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540797670845) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdaf6d5ec03a8ead5ed756ac0018000), (unpackWindows 11 3 5 0x127e22fc0097bbe527c804892ef7c9e48bc0020000), c2434t⟩
theorem c2434tll_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434tll.values = true := by
  decide +kernel
theorem c2434tlr_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434tlr.values = true := by
  decide +kernel
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20381677484) c2434tll c2434tlr (by decide +kernel) c2434tll_closed c2434tlr_closed
theorem c2434trl_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434trl.values = true := by
  decide +kernel
theorem c2434trr_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434trr.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2140956704202) c2434trl c2434trr (by decide +kernel) c2434trl_closed c2434trr_closed
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540797670845) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 2598065497
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f04ffc1f03040fc1c3f07c0010030430fc000c03030cc3f300c1
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fe3c03f003e00ffb03fec0fcbc3f2c03f7003200fc8003e
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 10278065497
noncomputable def c2436t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe3c03c003e0c3f403f20c0f800c103f04f030000c030300c3f000fd
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2436t⟩
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436t.values = true := by
  decide +kernel
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 14118065497
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdfc3f000c103f0430fc000c03030fc0c0f0fc
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3cffbf3fe3c0fc03fefc3f403f2000f833fe
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 15398065497
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9fe63dc7ab40020003da525e63dc7ab6f3580077110000000c8040000f71201fcd6001dc46f35800020125da3dc67d27f68f719f46cfe000e7500000000180011200006016eb8000180012e000e7b3f358000201
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfb6601ef31e7f9800058fbb6601ef31fed98075fe66cffb8f5b3aed98075fe625e6000163c002007bbc6bcd601ee2ebf35807b8ba000001ee249b3c8003aed9ac80000e08002000048e9adc0002e7804bee3d6ce
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660463820253) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf63dc40018000), (unpackWindows 13 3 5 0x367f012f3fcc979fdb3bb6735ba7f692edfcd779ac0020000), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660463820253) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 16678065497
noncomputable def c2439tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd003040fc1003f4f0fc000c030300c3f3f0fc
noncomputable def c2439tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3cffbf3fe3c0fc03fefc0c803f2000f833fe
noncomputable def c2439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2439tl c2439tr
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2439t⟩
theorem c2439tl_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tl.values = true := by
  decide +kernel
theorem c2439tr_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tr.values = true := by
  decide +kernel
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2439tl c2439tr (by decide +kernel) c2439tl_closed c2439tr_closed
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 20518065497
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fc03f2000f803fe003040fc1000c030300c3f000fd
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 21798065497
noncomputable def c2441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe3c0fc30fd00fc8003e003040fc1000c030300c3f000fd
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2441t⟩
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441t.values = true := by
  decide +kernel
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 102385237
noncomputable def c2442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fd0fc803e03303cc00c0c3000300c1
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2442t⟩
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  decide +kernel
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 102385257
noncomputable def c2443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf83c30ff40f20fc80c100f40cc00c0c300f300fd
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2443t⟩
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  decide +kernel
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 102385277
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30032c03f40032c0304c3cc0030400fd00f30c00c0c030000c000c03030c003303cc
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f0c3fc303f0cc0c30c30f0fc30030c00fec03f8c3f200fcb03f2000fb00c3
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 102385437
noncomputable def c2445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c0c30f0c00fc
noncomputable def c2445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffef3f43f203040fd33f403e
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2445t⟩
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tl.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tr.values = true := by
  decide +kernel
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 102385457
noncomputable def c2446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f400fdcc007f00100304f03c0c3f0c03c000c03030f00f003fc
noncomputable def c2446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc30c0fc30c30f30c33c30c30fecc3f803f2300cbc032000f803fe
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2446t⟩
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tl.values = true := by
  decide +kernel
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tr.values = true := by
  decide +kernel
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 230385237
noncomputable def c2447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f403f2c0304c0c1003f430cccc3303030000c300303003000c1
noncomputable def c2447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3cff0c0fc3c3f0ccfc300ffb03fe30fc8003ec00f8c3fe
noncomputable def c2447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2447tl c2447tr
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2447t⟩
theorem c2447tl_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447tl.values = true := by
  decide +kernel
theorem c2447tr_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447tr.values = true := by
  decide +kernel
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2447tl c2447tr (by decide +kernel) c2447tl_closed c2447tr_closed
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 230385437
noncomputable def c2448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cfc3ff3ffc30f3c3c00c0c30f0c0cfc
noncomputable def c2448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefff803e33f7cfd0fc80fe
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2448t⟩
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tl.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tr.values = true := by
  decide +kernel
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 230385477
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fdfc3f000c1003f430fc000c03030fc0c0f0fc
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30cff8f3fefcffbf03e00fc8003e3c0f803fe
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 2854385217
noncomputable def c2450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0fc803e0f0c0fd0ff40c100c0c3000f40f2
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2450t⟩
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  decide +kernel
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 7974385217
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf00f83fd0fc833e0304cf03fc033000c0c303cc00fd
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 422385217
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e0f0c3f203f43fd00f8cf03fc033000c0c303cc00c1
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 742385237
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdc03f400c13cf33f3ccc0307c0cc0cf33000c000c030303033333cc
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fcfc3f2c0fc8c3f2000f8cff3
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 742385277
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320cf3000c1003f4f00c000c03030cc033f00c
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccf0f3fc3cc30f300fc8003e303fb30f3
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 2) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 2) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 2) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 742385437
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0ffcfff3c3c00c0c30f0c0cfc
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff803e33f7cfd0fc83fe
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 742385457
noncomputable def c2456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f7ffcf0040c133f3cfc00c0c30f0f0ffc
noncomputable def c2456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fccffefff8cf300f8cfefff70320fcbcfe
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2456t⟩
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tl.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tr.values = true := by
  decide +kernel
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 806385237
noncomputable def c2457tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cc0cf3333cc3cf30c0cc000c03030c0033c0cc
noncomputable def c2457tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f23cff7f3fd00fc833fdc030400fdc03f733fd
noncomputable def c2457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2457tll c2457tlr
noncomputable def c2457trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffef3ff83ffecfffb0ffef0fc8003e03ff8cffe
noncomputable def c2457trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c2457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c2457trl c2457trr
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2457t⟩
theorem c2457tll_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tll.values = true := by
  decide +kernel
theorem c2457tlr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tlr.values = true := by
  decide +kernel
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2457tll c2457tlr (by decide +kernel) c2457tll_closed c2457tlr_closed
theorem c2457trl_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457trl.values = true := by
  decide +kernel
theorem c2457trr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457trr.values = true := by
  decide +kernel
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c2457trl c2457trr (by decide +kernel) c2457trl_closed c2457trr_closed
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 806385277
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00c800fd3c0f7f03d0cff7f00c0cf33300c000c030303c03000c1
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cc0ff30c3cf30f33c3ccf0fefc3f830fe000f8c0fecc3f80ffe
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 806385437
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0ffcfff3c3c00c0c30f0c0cfc
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff83f233f7cfd3ff403e
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 806385457
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7c3df0040c103f7cfc3ff3c3c00c0c3033f3ffc
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cc3f33ffbffe33cccfef3f83f2fff703200f83fe
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 870385237
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f403f2c0307c0c1003f4f0ccfc3303030000c30030f003000c1
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff3c3fcfcff30cffb33fef0fc8003ec00fbf3fe
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 870385337
noncomputable def c2462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c33c0ff000c0c303cc000c
noncomputable def c2462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc33e33f8ffe0ff43f2ff300c103f403e
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2462t⟩
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tl.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tr.values = true := by
  decide +kernel
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 870385357
noncomputable def c2463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300c13c33f0cf330ff03030f3000c0c3033c3c0c
noncomputable def c2463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30cf80fe33f80f20fc80fd30f4f3d0ff403e
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2463t⟩
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  decide +kernel
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 870385377
noncomputable def c2464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc0307cccf030ccc3f33cf03fc3c3000c0c3033c3ff0
noncomputable def c2464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f33cf8cfe0ff803e30f8ffd33f43fd0fc833e
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2464t⟩
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tl.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tr.values = true := by
  decide +kernel
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 870385437
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0ffcfff3c3c00c0c30f0c0cfc
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff803e33f7cfd0fc8cfe
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 870385457
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f40c1fff3c01f0f4cfcf3f3c3000c0c30f0f0ffc
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf30fcfffe0ff8ffe33cfc3e33f83f2fff703200fbcfe
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 870385477
noncomputable def c2467t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3fefcffbf03e00fc8003e0cff8f0fd0030400fd3c3f000300c0c3f030fc3f3f0fd
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2467t⟩
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 2) c2467t.values = true := by
  decide +kernel
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 870385537
noncomputable def c2468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c0c300fc00fc
noncomputable def c2468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe0ff8ffe0fc803e03043c103f40fe
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2468t⟩
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tl.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tr.values = true := by
  decide +kernel
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 870385557
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff3ffc0304cfc00c0c30f0f3cfc
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff803e0ff4ffd0fc8cfe
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 870385577
noncomputable def c2470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30fc803e33fbffc0307c3c00c0c30f3f00fd
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2470t⟩
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  decide +kernel
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 3494385217
noncomputable def c2471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3c03e0fc8ff20fcf3fdc3f43fdc0f403030c00c103f4cf2
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2471t⟩
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  decide +kernel
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 1062385237
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5eac000e990000000320122f599c5b608bd0079b4c72f401e6d31cbd66716d801163ccf4700006667180d5a80001030045800018000000000602d440000180a39600006016e58f33d44
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ccce0d7ab0f338d372dd99c56d8000007999222dd99c56db56a00799bab51c00016396e5ce2d7690008000163ad470003cadd5a8000dc840020003cad011738b5da4002666758e
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80622081) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c8f33cce3999c0018000), (unpackWindows 11 3 5 0xe5e88bd2f56d5a96a39cb7116e5b96022c0020000), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80622081) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 1062385437
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0304cfcf3f0ffc0fc0c3c00c0c30f0c3c3c
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0fc803e03f4cfdf3f40fe
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 1062385457
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd0f07c3df004ffcfff00c1f3f3c3c33f03f000c0c3030f03fc
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333cfcf33ffbcfe0ffbffe03f83f200fbffdf3f4ffdc0c8cfe
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
