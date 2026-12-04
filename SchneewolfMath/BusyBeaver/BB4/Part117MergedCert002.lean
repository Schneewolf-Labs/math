import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c2475M : Machine 4 := unpackMachine4 1062385477
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8000e6956b780039a50000000c806b1580037cc4d62000df3000034e32015ad6000df300004da7180011239b6a716f480001800000000060004480001808bd200006022b580037cc
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x135880735be000039b4e0e2b580735be226a01ce2d96b580735beac5601cd6fab17800048e0009369d2396b7800048eac5e000e694002000048e8ade00012380000073692
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385720129957) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731cdb369c0018000), (unpackWindows 11 3 5 0x44d5358d62f8adeb5beb15c56b5ad602240020000), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385720129957) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 1126385237
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x334900036210008000eeb400000032012668000e57199a000395c0001789c807349000040c013201de9100458000180000000006029240000180931600006032cc8077a44
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26683bc5f2d99a0ef17cb26583bc72f99960ef1cbe00003bc4e0c000007789200083bc7278002000058e013378bd9472ccde2f651a498000163b34900778b2
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2827699108781) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bc40018000), (unpackWindows 10 3 5 0x32cc809966684cd3349332c265949300020000), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2827699108781) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 1126385437
noncomputable def c2477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cfc3ff3ffc30f3c3c00c0c30f0c0cfc
noncomputable def c2477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0fc803e03f4cfdf3f40fe
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2477t⟩
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tl.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tr.values = true := by
  decide +kernel
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 1126385457
noncomputable def c2478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f7cfd0f07c010307c3d3ff0cfcf3f0c3c00c0c30f0f3ffc
noncomputable def c2478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f3fff83fe3ff8cf333f803e03fb0323ff7ffd0fcbcfe
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2478t⟩
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  decide +kernel
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 99353237
noncomputable def c2479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fd00f80cc00c0c3000300c1
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2479t⟩
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  decide +kernel
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 99513257
noncomputable def c2480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f400200f8001030400c00c0c30033003d
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2480t⟩
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  decide +kernel
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 99673257
noncomputable def c2481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f400200f8001030400c00c0c30033003d
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2481t⟩
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  decide +kernel
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 99833257
noncomputable def c2482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f400200f8001030400c00c0c30033003d
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2482t⟩
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  decide +kernel
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 99993257
noncomputable def c2483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c03e03f4002000c001030400c00c0c30033003d
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2483t⟩
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  decide +kernel
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 100313257
noncomputable def c2484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f400200f8001030400c00c0c30033003d
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2484t⟩
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  decide +kernel
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 100473257
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f400200f8001030400c00c0c30033003d
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 100633257
noncomputable def c2486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f400200f8001030400c00c0c30033003d
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2486t⟩
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  decide +kernel
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 100793257
noncomputable def c2487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c03e03f4002000c001030400c00c0c30033003d
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2487t⟩
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  decide +kernel
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 101113257
noncomputable def c2488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f403200f8001030400c00c0c30033003d
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2488t⟩
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  decide +kernel
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 101273257
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c0103070c103330cc00c0c300030001
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c30c3c3cf0c03ec3f4032c0c80c3
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 101433257
noncomputable def c2490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c3f0c803230c803e00f4001030400c00c0c3003300fd
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2490t⟩
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  decide +kernel
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 101593257
noncomputable def c2491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc100f400103070c100300cc00c303030c30cc
noncomputable def c2491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c3c0f8c03c3f403200f80c3
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2491t⟩
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tl.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tr.values = true := by
  decide +kernel
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 101913257
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f07001c330001030400c30300f000c0c30c3c00cc
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f0c3c3f80c30f0c03200f80fd3f0403dc3f40fe
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 102073257
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f403200f8001030400c00c0c30033003d
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 102233257
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c03e030c0f20ff40320fc803d00040c1033003030c000c0f300fd
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 102393257
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f403200f8001030400c00c0c30033003d
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 99353277
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303f403e033003030c00c1
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 101273377
noncomputable def c2497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdc3300c100c0c3003330c1
noncomputable def c2497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c03eccc8f32fccb03e
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2497t⟩
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tl.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tr.values = true := by
  decide +kernel
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 101593377
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd30cbcc1c304cc103f40ccc330c3000c3030c0300c1
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3330fcc3cf0c03ec0f8f320ccb332fccbc03
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 3939353457
noncomputable def c2499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f403e0f0c0c100c0c3003f0c3d
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2499t⟩
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  decide +kernel
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 5219353457
noncomputable def c2500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c03e000c3c30304c3d00c0c3003f00fd
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2500t⟩
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  decide +kernel
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 7779353457
noncomputable def c2501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40fc0ff00c13cc0cf000c0c300cc0ff0
noncomputable def c2501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cf83c3033cffd03f4cfd0ff403e
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2501t⟩
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501tl.values = true := by
  decide +kernel
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501tr.values = true := by
  decide +kernel
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 15459353457
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f403e0f0c0c100c0c3003f0c3d
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 18019353457
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f70c13307cc103f30fc00c303030c00c1
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fffc330fc0ff0f0f3c300fb03ef00cfc3
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 20579353457
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfd0c0f4f03d003040ffc0fff00fc100ff000fc0c3f003f0000c0303003fc033fc
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0cffc0fff0c3fc03c3003fc03ff00ff8fffd000f8f3fd3c3f433fd0fff40ffe
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 24419353457
noncomputable def c2505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f403e0f0c0c100c0c3003f0c3d
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2505t⟩
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  decide +kernel
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 1379353477
noncomputable def c2506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3ccfd00f8c3e03f00c100c0c30f0c00fd
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2506t⟩
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  decide +kernel
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 2659353477
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3ccfd00f8c3e03f00c100c0c30f0c00fd
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 5219353477
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0cc3e000c00f33f40c103f7c3000c0c3003f003e
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 11619353477
noncomputable def c2509tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14d3a2efba0048e8bbee80123806fba0002801bee80ed3a2efba0534e0000600ed3806fba00000000060004380001803b4e00006014d3806fba0
noncomputable def c2509tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x534ef442e80123c2efba000290bbee80ed3bd10ba00028fbbee80ed3c2efba03b4efbbee814d3beefba0048efbbee814d3c2efba0
noncomputable def c2509tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2720988064) c2509tllll c2509tlllr
noncomputable def c2509tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b4ef45daf14d380036bc048e000daf000500036bc048f0442e8000a4110ba00028f442e80ed3c110ba0534f0442e80ed380036bc
noncomputable def c2509tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1437ddaf0ed38df76bc534e37ddaf01238df76bc534f045daf0123c1176bc048ef45daf00053d176bc3b4f045daf000541176bc
noncomputable def c2509tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1431227692732) c2509tllrl c2509tllrr
noncomputable def c2509tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78312967072) c2509tlll c2509tllr
noncomputable def c2509tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1238de8bc0001437a2f0000522176bc3b4e37a2f014d38de8bc03b4e885daf14d3a2176bc534f77ddaf0123ddf76bc001577ddaf0123a2176bc
noncomputable def c2509tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x69da000de740052208bc00000000c804002000379d3b4e8822f014d3a208bc0534f77a2f00123dde8bc0001577a2f00123a208bc0
noncomputable def c2509tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018945244096) c2509tlrll c2509tlrlr
noncomputable def c2509tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x69da37dde76476c11779d029b045de74009411779d029af45de740093d1779d029a000de75a76bd1779d91daf45de75a76c11779d
noncomputable def c2509tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24885de75a76a21779d91da885de740a6a21779d91db77dde740a6ddf779d029a37dde740090df779d69db77dde740095df779d
noncomputable def c2509tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2505725409181) c2509tlrrl c2509tlrrr
noncomputable def c2509tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2505710778269) c2509tlrl c2509tlrr
noncomputable def c2509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018945304252) c2509tll c2509tlr
noncomputable def c2509trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24768de83de029a37a0f7a476800038e029a0000e39a768de83de0000885e544002000038e0001045e4a40000df7951000177de545a76800038e
noncomputable def c2509trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x91da01bcf780a6a2083de00248820f79a76806f3de002577a0f79a76a2083de69db77a0f7a476dde83de029b77a0f7a476a2083de
noncomputable def c2509trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430501854) c2509trlll c2509trllr
noncomputable def c2509trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x69db0bbcf7a476beef3de029afbbcf780093eef3de029a8bbcf7800922ef3de002401bcf79a76a2ef3de91da8bbcf79a76beef3de
noncomputable def c2509trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x250440f79a76c1103de91db0440f780a6c1103de91daf440f780a6bd103de029b0bbcf7800942ef3de69daf440f780093d103de
noncomputable def c2509trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2505780949982) c2509trlrl c2509trlrr
noncomputable def c2509trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44694959070) c2509trll c2509trlr
noncomputable def c2509trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2476a20881f029a882207c0a6dde881f002577a207da76a20881f002437a207da76dde881f69da37a207e4768de881f029a37a207e476dde881f
noncomputable def c2509trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x48e8bbd0dc005006f4373b4e8bbd0dd4d3a2ef4373b4e01bd0dd4d3806f437000037a28ac0005de8a2b000088228ac123806f437
noncomputable def c2509trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2451605535) c2509trrll c2509trrlr
noncomputable def c2509trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x534ef4410dc123c2ef43700150bbd0dced3bd104370014fbbd0dced3c2ef4373b4efbbd0dd4d3beef437048efbbd0dd4d3c2ef437
noncomputable def c2509trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1044152c0003eef54b00010bbd52c0003d1054b048f04410dc00541104370014f4410dced3c110437534f04410dc00022ef54b
noncomputable def c2509trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78312965175) c2509trrrl c2509trrrr
noncomputable def c2509trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1378808887) c2509trrl c2509trrr
noncomputable def c2509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 455955) c2509trl c2509trr
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64059689) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x442f77dc6fbc1177a2f0441e8842ef7dde8bbc037a208bbd037a00018000), (unpackWindows 10 3 5 0x9014d91dad3b40050247534e769c0020000), c2509t⟩
theorem c2509tllll_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tllll.values = true := by
  decide +kernel
theorem c2509tlllr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tlllr.values = true := by
  decide +kernel
theorem c2509tlll_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2720988064) c2509tllll c2509tlllr (by decide +kernel) c2509tllll_closed c2509tlllr_closed
theorem c2509tllrl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tllrl.values = true := by
  decide +kernel
theorem c2509tllrr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tllrr.values = true := by
  decide +kernel
theorem c2509tllr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1431227692732) c2509tllrl c2509tllrr (by decide +kernel) c2509tllrl_closed c2509tllrr_closed
theorem c2509tll_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78312967072) c2509tlll c2509tllr (by decide +kernel) c2509tlll_closed c2509tllr_closed
theorem c2509tlrll_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tlrll.values = true := by
  decide +kernel
theorem c2509tlrlr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tlrlr.values = true := by
  decide +kernel
theorem c2509tlrl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018945244096) c2509tlrll c2509tlrlr (by decide +kernel) c2509tlrll_closed c2509tlrlr_closed
theorem c2509tlrrl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tlrrl.values = true := by
  decide +kernel
theorem c2509tlrrr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tlrrr.values = true := by
  decide +kernel
theorem c2509tlrr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2505725409181) c2509tlrrl c2509tlrrr (by decide +kernel) c2509tlrrl_closed c2509tlrrr_closed
theorem c2509tlr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2505710778269) c2509tlrl c2509tlrr (by decide +kernel) c2509tlrl_closed c2509tlrr_closed
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018945304252) c2509tll c2509tlr (by decide +kernel) c2509tll_closed c2509tlr_closed
theorem c2509trlll_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trlll.values = true := by
  decide +kernel
theorem c2509trllr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trllr.values = true := by
  decide +kernel
theorem c2509trll_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430501854) c2509trlll c2509trllr (by decide +kernel) c2509trlll_closed c2509trllr_closed
theorem c2509trlrl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trlrl.values = true := by
  decide +kernel
theorem c2509trlrr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trlrr.values = true := by
  decide +kernel
theorem c2509trlr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2505780949982) c2509trlrl c2509trlrr (by decide +kernel) c2509trlrl_closed c2509trlrr_closed
theorem c2509trl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44694959070) c2509trll c2509trlr (by decide +kernel) c2509trll_closed c2509trlr_closed
theorem c2509trrll_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trrll.values = true := by
  decide +kernel
theorem c2509trrlr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trrlr.values = true := by
  decide +kernel
theorem c2509trrl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2451605535) c2509trrll c2509trrlr (by decide +kernel) c2509trrll_closed c2509trrlr_closed
theorem c2509trrrl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trrrl.values = true := by
  decide +kernel
theorem c2509trrrr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trrrr.values = true := by
  decide +kernel
theorem c2509trrr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78312965175) c2509trrrl c2509trrrr (by decide +kernel) c2509trrrl_closed c2509trrrr_closed
theorem c2509trr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1378808887) c2509trrl c2509trrr (by decide +kernel) c2509trrl_closed c2509trrr_closed
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 455955) c2509trl c2509trr (by decide +kernel) c2509trl_closed c2509trr_closed
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64059689) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 14179353477
noncomputable def c2510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7cfc03040fc00c0c30f0c0cfc
noncomputable def c2510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc3ef3f403e30f83c3
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2510t⟩
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  decide +kernel
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 15459353477
noncomputable def c2511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30ffccfd00f8c3e03f00c100c0c30f0c00fd
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2511t⟩
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  decide +kernel
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 18019353477
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f4cc1f3070fd03040fcc3f0c3000c3030f0c30c1
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ffff0f3c33f0fc03c0f8c3e0f0fc3f
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 21859353477
noncomputable def c2513tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1098de96bc001497a5af14d98de96bc0426000daf00050de96bc9b6637a5af000500036bc5366000daf14d380001800000000060004380001809b4e00006026d980036bc
noncomputable def c2513tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6cda37a5f361368de97cd000037a60a400025e9829029a37a5f340a6800379d6cda000de7400000032019b6697a5af0109a5e96bc0008000de76136800379d
noncomputable def c2513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432813999804) c2513tll c2513tlr
noncomputable def c2513trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8006f9a6029af4be699b36806f9a684da0000e380a6806f9a684da01be698002000038e029a0000e3a136a5e97cd029a97a5f35b36a5e97cd002097a5f35b36800038e
noncomputable def c2513trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x426f4bd2dc0003d2f5430014f4bd2dd4d9bd2f4b79b66f4bd2dd4d9806f4b79b6601bd2dc000006f51384daf4be6980083d2f9a6001401bd2dc109806f4b7
noncomputable def c2513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870119762342) c2513trl c2513trr
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162071501) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1e97806f4bd237a40018000), (unpackWindows 10 3 5 0x109cdb353660042136b66d029a00280020000), c2513t⟩
theorem c2513tll_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513tll.values = true := by
  decide +kernel
theorem c2513tlr_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513tlr.values = true := by
  decide +kernel
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432813999804) c2513tll c2513tlr (by decide +kernel) c2513tll_closed c2513tlr_closed
theorem c2513trl_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513trl.values = true := by
  decide +kernel
theorem c2513trr_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513trr.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870119762342) c2513trl c2513trr (by decide +kernel) c2513trl_closed c2513trr_closed
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162071501) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 9059353497
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703d03070c1330703c03f0c3000c303000f30fc
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3303ccc30f0f3c3300c0c3c3f403ec0fb0c3
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 10339353497
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e0f0c0c100c0c3003f00fd
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 23139353497
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc103f40c1c304cc130f00fc00c303030c30fc
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff3c33f0ffc3c3fbc0300fb03e03f83c3
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 101433577
noncomputable def c2517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3f200f8cfe03f00c100c0c30f0f00fd
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2517t⟩
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  decide +kernel
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 227353237
noncomputable def c2518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0fe00fb03ec3f80fdc304cc13030030c0c0c3003070fd
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2518t⟩
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  decide +kernel
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 227513257
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c303f800200fb0fe03f40c1c304c0c00c0c30c0070fd
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 227673257
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0fe000803ec3f80fd03070c1000403030c0c0cc0070fd
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 227833257
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c303f800200fb0fe03f40c1c304c0c00c0c30c0070fd
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 227993257
noncomputable def c2522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0fe00f80fe000f0fdc3040fdc00403030c0c0c0304002
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2522t⟩
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  decide +kernel
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 228313257
noncomputable def c2523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c13304c0c00c303030c3001
noncomputable def c2523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fe000803ec0fb0fe
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2523t⟩
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tl.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tr.values = true := by
  decide +kernel
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 228473257
noncomputable def c2524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0fe000803ec3f80fd03070c1000403030c0c0cc0070fd
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2524t⟩
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  decide +kernel
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 228633257
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040fdc3f700100c0c3030300c1
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fe300803ec0fb0fe
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 228793257
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f700100c0c3030300c1
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c00300f80fec3fb003
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 229113257
noncomputable def c2527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c303f803200fb0fe03f40c1c304c0c00c0c30c0070fd
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2527t⟩
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  decide +kernel
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 229273257
noncomputable def c2528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c30700100c0c303030c01
noncomputable def c2528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fe00cb03200fb0fe
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2528t⟩
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  decide +kernel
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 229433257
noncomputable def c2529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040fdc3f700100c0c3030300c1
noncomputable def c2529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fef0c803e03f83c3
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2529t⟩
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tl.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tr.values = true := by
  decide +kernel
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 229593257
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f700100c0c3030300c1
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0fec0c803e03f8c03
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 229913257
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0c00c0c3003c3001
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c3f83c3cf0c03e03f70fd00c80fe
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 230073257
noncomputable def c2532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c303f803200fb0fe03f40c1c304c0c00c0c30c0070fd
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2532t⟩
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  decide +kernel
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 230233257
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc80f2c3f703d03f73fd0304fccc004c0c00c0c3033330c1
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc30ffb3fe0f0f03e03f8ff20fcb3f200fb0fe
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 230393257
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f700100c0c3030300c1
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c300f80fec3fb0c3
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 227513277
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c3f803e03f83c3c3f70c103f4c0c00c0c300307002
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 227673277
noncomputable def c2536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0fec00803ec3fb0fdc3040fd000403030c0c0c0304002
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2536t⟩
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  decide +kernel
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 227833277
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c303fb00200fb0fec3f70c103f4c0c00c0c300304002
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 227993277
noncomputable def c2538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0fe00f80fe000c00203f70fd030403030c0c0cc307002
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2538t⟩
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  decide +kernel
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 228313277
noncomputable def c2539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c00803e03f80c100c0c3030300fd
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2539t⟩
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  decide +kernel
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 228473277
noncomputable def c2540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f00200f80fe30040c100c0c3030300fd
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2540t⟩
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  decide +kernel
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 228633277
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0200f80fe03040fd00c0c303033002
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 228793277
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c03e03f8c0303040fd00c0c303033002
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 229113277
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c3f803e03f83c3c3f70c103f4c0c00c0c300307032
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 229273277
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c303fb03200fb0fe03f40c1c304c0c00c0c3030070fd
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 229433277
noncomputable def c2545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80fdc3f40c100c0c3030330c1
noncomputable def c2545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fef0c803e03f83c3
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2545t⟩
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tl.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tr.values = true := by
  decide +kernel
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 229593277
noncomputable def c2546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c3f803e03f8c03c3f70c103f4c0c00c0c300307032
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2546t⟩
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  decide +kernel
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 229913277
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff40c1c3040fd3030ccc00c0c3033c0fcc
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f3fe0f0f3c303fb0fec0c803ec0f83fe
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 230073277
noncomputable def c2548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0fe00fb03ec3fb0fd33040fd030403030c0c0cc307032
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2548t⟩
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  decide +kernel
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 230233277
noncomputable def c2549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040fdc3f4ccc00c0c3030300c1
noncomputable def c2549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff83c3cf0f0fe00fb03e03f83fe
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2549t⟩
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549tl.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549tr.values = true := by
  decide +kernel
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 230393277
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0fec0f80fe330f03203f70fd030403030c0c0cc30403e
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 227513297
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c3f803e03fb003c3f70c103f4c0c00c0c300304002
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 227673297
noncomputable def c2552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0fe00f80fec00f0fdc3040fd000403030c0c0c0304002
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2552t⟩
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  decide +kernel
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 227833297
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c3f803e03fb003c3f70c103f4c0c00c0c300304002
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 227993297
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c00303fb0fec00c00203f70fd030403030c0c0cc30403e
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 228313297
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304cc103f4c0c00c303030c00c1
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0fe00fb03e03fb003
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 228473297
noncomputable def c2556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c30400100c0c303033001
noncomputable def c2556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0fe000803e03fb003
noncomputable def c2556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2556tl c2556tr
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2556t⟩
theorem c2556tl_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tl.values = true := by
  decide +kernel
theorem c2556tr_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tr.values = true := by
  decide +kernel
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2556tl c2556tr (by decide +kernel) c2556tl_closed c2556tr_closed
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 228633297
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c3030330c1
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0fe00fb03e03fb003
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 228793297
noncomputable def c2558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c00303fb0fec00c00203f70fd030403030c0c0cc30403e
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2558t⟩
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  decide +kernel
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 229113297
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c3f803e03fb003c3f70c103f4c0c00c0c300304032
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 229273297
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f4c0100c0c3030300c1
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0fec0c803e03fb003
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 229433297
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203f70fd00c80c100c0c3030330c1
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f00300f80fec3f83c3
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 229593297
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fdc3f40c100c0c3030330c1
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f00300f80fec3f8c03
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 229913297
noncomputable def c2563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c0c0c00c0c3003c00c1
noncomputable def c2563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c00c3c3cf0c0fec3f403200fb0fe
noncomputable def c2563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2563tl c2563tr
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2563t⟩
theorem c2563tl_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tl.values = true := by
  decide +kernel
theorem c2563tr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tr.values = true := by
  decide +kernel
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2563tl c2563tr (by decide +kernel) c2563tl_closed c2563tr_closed
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 230073297
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c3f803e03fb003c3f70c103f4c0c00c0c300304032
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 230393297
noncomputable def c2565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fdc3f40c100c0c3030330c1
noncomputable def c2565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c303fb0fec00f0c3
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2565t⟩
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tl.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tr.values = true := by
  decide +kernel
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 227513457
noncomputable def c2566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0f0fe00f80fe0f0f0fdc3040fdf00403030c0c3c0307002
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2566t⟩
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  decide +kernel
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 227673457
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f400100c0c3030f3c01
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fec00803e03f83c3
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 227833457
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7c0100c0c3030f00c1
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fec00803e03f83c3
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 227993457
noncomputable def c2569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040fdc3f7c0100c0c3030f00c1
noncomputable def c2569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0c00300f80fec3f83c3
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2569t⟩
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tl.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tr.values = true := by
  decide +kernel
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 228473457
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0c0fdc00803e3007c0100c0c3030f00c1
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 228793457
noncomputable def c2571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c3c300f80fe300c0c103f4c3c00c0c30f007002
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2571t⟩
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  decide +kernel
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 229113457
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0f0fe00f80fe0f0f0fdc3040fdf00403030c0c3c0307032
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 229273457
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304c0100c0c3030f3c01
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fec0c803e03f83c3
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 229433457
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040fdc3f7c0100c0c3030f00c1
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fef0c803e03f83c3
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 229593457
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7c0100c0c3030f00c1
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0cc0300f80fec3f83c3
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 230073457
noncomputable def c2576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc304cc1f307c0100c0c3030f00c1
noncomputable def c2576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0fec0c803ec0fb0fe
noncomputable def c2576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2576tl c2576tr
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2576t⟩
theorem c2576tl_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tl.values = true := by
  decide +kernel
theorem c2576tr_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tr.values = true := by
  decide +kernel
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2576tl c2576tr (by decide +kernel) c2576tl_closed c2576tr_closed
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 230393457
noncomputable def c2577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040fdc3f7c0100c0c3030f00c1
noncomputable def c2577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0ccc3c0f80fec3fbcc3
noncomputable def c2577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2577tl c2577tr
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2577t⟩
theorem c2577tl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tl.values = true := by
  decide +kernel
theorem c2577tr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tr.values = true := by
  decide +kernel
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2577tl c2577tr (by decide +kernel) c2577tl_closed c2577tr_closed
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 227513477
noncomputable def c2578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc304cc1f304c3c00c303030c00c1
noncomputable def c2578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0fef00803ec0fb0fe
noncomputable def c2578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2578tl c2578tr
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2578t⟩
theorem c2578tl_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tl.values = true := by
  decide +kernel
theorem c2578tr_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tr.values = true := by
  decide +kernel
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2578tl c2578tr (by decide +kernel) c2578tl_closed c2578tr_closed
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 227673477
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f400100c0c3030f3001
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fef00803e03f83c3
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 227833477
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c3030f30c1
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fef00803e03f83c3
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 227993477
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203f70fd00080c100c0c3030f30c1
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f00303fb0fe000c3c3
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 228313477
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00803e03f80c100c0c3030f00fd
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 229273477
noncomputable def c2583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4c0100c0c3030f3c01
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fef0c803e03f83c3
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2583t⟩
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tl.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 229433477
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0c803e03f80c100c0c3030f00fd
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 229593477
noncomputable def c2585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203f70fdc0c80c100c0c3030f30c1
noncomputable def c2585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc0303fb0fe300c3c3
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2585t⟩
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  decide +kernel
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 230233477
noncomputable def c2586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83c300f80fe33f80c103f4c3c00c0c30f0f3c32
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2586t⟩
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  decide +kernel
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 227513497
noncomputable def c2587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0fc0303fb0fe0f0f00203f70fd030403030c0c3cc30403e
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2587t⟩
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  decide +kernel
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 227673497
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040fdc3f400100c0c3030f00c1
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc0300f80fec3f83c3
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 227833497
noncomputable def c2589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c3030f30c1
noncomputable def c2589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc0300f80fec3f83c3
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2589t⟩
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  decide +kernel
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 227993497
noncomputable def c2590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c3030f30c1
noncomputable def c2590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc0303fb0fe000c3c3
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2590t⟩
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tl.values = true := by
  decide +kernel
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tr.values = true := by
  decide +kernel
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 228473497
noncomputable def c2591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c3c3c00803e03fbc010304c3c00c0c3030040fd
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2591t⟩
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  decide +kernel
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 228793497
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c030f0c03e03f8c0303040fd00c0c3030f3002
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 229113497
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0fc0303fb0fe0f0f03203f70fd030403030c0c3cc30403e
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 229273497
noncomputable def c2594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f4c0100c0c3030f00c1
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc0300f80fec3f83c3
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2594t⟩
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tl.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 229433497
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203f70fdc0c80c100c0c3030f30c1
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc0300f80fec3f83c3
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 229593497
noncomputable def c2596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80fdc3f40c100c0c3030f30c1
noncomputable def c2596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc0303fb0fe300c3c3
noncomputable def c2596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2596tl c2596tr
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2596t⟩
theorem c2596tl_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tl.values = true := by
  decide +kernel
theorem c2596tr_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tr.values = true := by
  decide +kernel
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2596tl c2596tr (by decide +kernel) c2596tl_closed c2596tr_closed
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 230073497
noncomputable def c2597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3307cc103f40c100c0c3030f30c1
noncomputable def c2597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0f0fe00fb03e03fbc03
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2597t⟩
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tl.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tr.values = true := by
  decide +kernel
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 230393497
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03f70fdc0c80c100c0c3030f30c1
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0ccc303fb0fef00fcc3
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 2851513217
noncomputable def c2599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f80c30f0c03d03f400100c0c300304002
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2599t⟩
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  decide +kernel
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 2851673217
noncomputable def c2600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f80c30f0c03d03f400100c0c300304002
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2600t⟩
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  decide +kernel
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 2851833217
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f80c30f0c03d03f400100c0c300304002
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 2851993217
noncomputable def c2602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0c300f80030f0c03d03f400100c0c300304002
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2602t⟩
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  decide +kernel
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 2852313217
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f80c30f0c03d03f400100c0c300304002
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 2852473217
noncomputable def c2604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f80c30f0c03d03f400100c0c300304002
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2604t⟩
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  decide +kernel
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 2852633217
noncomputable def c2605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f80c30f0c03d03f400100c0c300304002
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2605t⟩
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  decide +kernel
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 2852793217
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0c300f80030f0c03d03f400100c0c300304002
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 2853113217
noncomputable def c2607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f80c30f0c03d03f400100c0c300304032
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2607t⟩
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  decide +kernel
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 2853273217
noncomputable def c2608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc803d03f70fd30040c100c0c3000070c1
noncomputable def c2608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3f0c00f033c3c300f80c3c30f3c3
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2608t⟩
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tl.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tr.values = true := by
  decide +kernel
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 2853433217
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf030fc3200f83c300c803d03f400100c0c300304c32
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 2853593217
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80fdc3f403203070c100c0c30000403d
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cfc3003c0cfc30c3c3c00cc03030f3c3
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 2854073217
noncomputable def c2611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f80c30f0c03d03f400100c0c300304032
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2611t⟩
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  decide +kernel
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 2854233217
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0c30fc803e0f0c03203f43fd030403030c000100f40f2
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 2854393217
noncomputable def c2613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f80c30f0c03d03f400100c0c300304032
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2613t⟩
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  decide +kernel
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 4131353217
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f83c3030403030c00fd
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 7971353217
noncomputable def c2615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cf83fd00f83c30304cf03fc033000c0c303cc00fd
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2615t⟩
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  decide +kernel
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 9251673217
noncomputable def c2616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf030c0c200f83c303f40c100f400100c0c300c04002
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2616t⟩
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  decide +kernel
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 9251833217
noncomputable def c2617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030803e0f0c0c100c0c300c040fd
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2617t⟩
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  decide +kernel
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 9252313217
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ff00c04f3000c0c300cc0cf0
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c03e0ff40c20f0833e
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 9253273217
noncomputable def c2619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200f83c30304c3d00c0c300c040fd
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2619t⟩
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  decide +kernel
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 10531673217
noncomputable def c2620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0f0c0fd00c0c300304302
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2620t⟩
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  decide +kernel
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 10531833217
noncomputable def c2621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030803e0f0c0fd00c0c300304302
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2621t⟩
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  decide +kernel
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 10532313217
noncomputable def c2622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cf830200f83c303f4ff00304f3000c0c3033c03fd
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2622t⟩
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  decide +kernel
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 10533273217
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc80fdc3f4332c304cc100c0c300307cc1
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3f0ffc3033c3c3fcc803ec0fb3c3
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 10534073217
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cf833200f83c303f4ff00304f3000c0c3033c03fd
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 15651353217
noncomputable def c2625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e0f0cc3d00c0c3003040fd
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2625t⟩
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  decide +kernel
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 16931353237
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f403ec3f7cc103f4cfdc307c0c0304c3000c3030f0c0cc1
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff03ff0ffcfff3c33f0fcfe30f8cfe0f0ffc3
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 16931353297
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e33fbcfdc3f4cfd00f80c1c307c3000c0c30f0300fd
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc3fc3ffcffcfc3ff0c3c3000f003cf0c0ff
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 16931353337
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff30f8cfd00f8cfe0304c0cf033c3000c0c3000300fd
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 16931353357
noncomputable def c2629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33f803e30f83c303f40c130f7c3000c0c30f030cfd
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2629t⟩
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  decide +kernel
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 16931353377
noncomputable def c2630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccfe00f8c3e0f0c0c103f7c3000c0c30f030cfd
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2630t⟩
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  decide +kernel
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 16931353437
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f7c3c00c0c30f0c00c1
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3c330f8cfef3f80ff
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 16931353497
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e33fbcfdc3f4cfd00f80c1c307c3000c0c30f0f00fd
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff03ff0ffcfff3c33f0fc03000f0030f0ffc3
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 16931353537
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c300fc00fc
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0ff8ffe0f0cc3e03f8cfd0f040fd00f8cfe
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 16931353557
noncomputable def c2634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccfe00f8c3e0f0c0c103f7c3000c0c30f0f0cfd
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2634t⟩
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  decide +kernel
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 16931353577
noncomputable def c2635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccfe00f8c3e0f0c0c103f7c3000c0c30f0f0cfd
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2635t⟩
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  decide +kernel
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 16931353597
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cfdf3f403ef0f00c100c0c30f0c00fd
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff33fbcfe0f0ccff
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 20771353257
noncomputable def c2637tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3300ff00ffc003f0000c030300c3c033f0
noncomputable def c2637tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff4c0fd00ff4c03d0ff3000c103f0400fd
noncomputable def c2637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c2637tll c2637tlr
noncomputable def c2637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcc0ff300fc00ff00ffc0fc300f0c33c303ff8cffd000f803fe0c30c3fc3
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2637t⟩
theorem c2637tll_closed : every (GhostNGram.checkLocal c2637M c2637S 2) c2637tll.values = true := by
  decide +kernel
theorem c2637tlr_closed : every (GhostNGram.checkLocal c2637M c2637S 2) c2637tlr.values = true := by
  decide +kernel
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 2) c2637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c2637tll c2637tlr (by decide +kernel) c2637tll_closed c2637tlr_closed
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 2) c2637tr.values = true := by
  decide +kernel
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 2) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 20771353277
noncomputable def c2638tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c8e000e4d00438db1934000001b62a0000362d8a8010e000e4d0f23806d8a0010ed8b6280f238000180000000006000438000180010e01b6280f23b62d8a0
noncomputable def c2638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x91e436c5e7400245b179d91e4000de740020db179d21e436c5e7400045b12010008000de740000003201010f16c64d0f23c5b1934000036c4804879000379d
noncomputable def c2638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1040335968564) c2638tll c2638tlr
noncomputable def c2638trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1bd44c000362f5130008d8b4f18879362d3c691e4d8b4f18002006d3c621e401b4f18879000038e91e516c5e74002000038e91e40000e3a479006d3c6
noncomputable def c2638trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x10ed8bd12cf23b62f44b001516c5afc043806f44b3c8e01bd12c0050db16bf21d116c5afc8740db16bf91d0000dafc00500036bf91d036c5afe47445b16bf
noncomputable def c2638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 580894340799) c2638trl c2638trr
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 582309582749) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22d88db16c5a01b40018000), (unpackWindows 6 3 5 0x247910f23c8e021c0020000), c2638t⟩
theorem c2638tll_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638tll.values = true := by
  decide +kernel
theorem c2638tlr_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638tlr.values = true := by
  decide +kernel
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1040335968564) c2638tll c2638tlr (by decide +kernel) c2638tll_closed c2638tlr_closed
theorem c2638trl_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638trl.values = true := by
  decide +kernel
theorem c2638trr_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638trr.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 580894340799) c2638trl c2638trr (by decide +kernel) c2638trl_closed c2638trr_closed
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 582309582749) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 20771353457
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f430fd03f043ffc00304f03d0cff030fc00ff003f0000c0303003fc00ffc
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff00ffc00ff0c3fc33ff03ff8003e00ff83ffd0cff4f3fd3fff403c3
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 2) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 2) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 2) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 20771353477
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0400fdffff03ffc3fff000c1fc3f030fc3c3f3f030000c0303000fc00ffc
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc00fffcff803c30cffc03fe0cff8f03efc3f4003efc0f8f3fe
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c2641M : Machine 4 := unpackMachine4 23332313217
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff00f83fd0f0833e0304cf03fc033000c0c303cc00fd
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 419353217
noncomputable def c2642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83c303f43fd00f8cf03fc033000c0c303cc00c1
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2642t⟩
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  decide +kernel
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 483513237
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf83c303f40c20f083cc0c0400c00c0c3003300c1
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 483513257
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040010c040cc00c0c3000303cc
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c03e030c0c203f43fd00083c2
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 483513277
noncomputable def c2645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f0c3fc000c30300f033c033000c0c303cc03f0
noncomputable def c2645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dc3043c1cf073013c04fcc33303cc0c040c1
noncomputable def c2645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2645tll c2645tlr
noncomputable def c2645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0803e030b0c20f0b0020c0b3fdc3f43fd000b302
noncomputable def c2645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3c30ccc30f0c3fecff80fe0cfb33ec3f80c3
noncomputable def c2645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2645trl c2645trr
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2645t⟩
theorem c2645tll_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tll.values = true := by
  decide +kernel
theorem c2645tlr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tlr.values = true := by
  decide +kernel
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2645tll c2645tlr (by decide +kernel) c2645tll_closed c2645tlr_closed
theorem c2645trl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645trl.values = true := by
  decide +kernel
theorem c2645trr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645trr.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2645trl c2645trr (by decide +kernel) c2645trl_closed c2645trr_closed
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 483513597
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c3c203f40c200f83fc0c0403c00c0c3003f00c1
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 483673217
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303083c200f803d03f430100c0c3003043fd
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 483833237
noncomputable def c2648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c2648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf010304301cf30fcccc070cc3330f0c0c3330c03303cc
noncomputable def c2648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2648tll c2648tlr
noncomputable def c2648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0b3c203083fdcff70c203f433dccf73c133043c13f070fd
noncomputable def c2648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c2648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2648trl c2648trr
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2648t⟩
theorem c2648tll_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tll.values = true := by
  decide +kernel
theorem c2648tlr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tlr.values = true := by
  decide +kernel
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2648tll c2648tlr (by decide +kernel) c2648tll_closed c2648tlr_closed
theorem c2648trl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648trl.values = true := by
  decide +kernel
theorem c2648trr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648trr.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2648trl c2648trr (by decide +kernel) c2648trl_closed c2648trr_closed
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 483833257
noncomputable def c2649tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c2649tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dcf0703d0cf40c10c073013c070c1
noncomputable def c2649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c2649tll c2649tlr
noncomputable def c2649trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2030b0c20f08002c3f43fdcff4302
noncomputable def c2649trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c30cf80fe0ffb0c3
noncomputable def c2649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2649trl c2649trr
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2649t⟩
theorem c2649tll_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tll.values = true := by
  decide +kernel
theorem c2649tlr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tlr.values = true := by
  decide +kernel
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c2649tll c2649tlr (by decide +kernel) c2649tll_closed c2649tlr_closed
theorem c2649trl_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649trl.values = true := by
  decide +kernel
theorem c2649trr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649trr.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2649trl c2649trr (by decide +kernel) c2649trl_closed c2649trr_closed
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 483833277
noncomputable def c2650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c2650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0fd0ff73fd0cf733d3c040c1c3040fd
noncomputable def c2650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c2650tll c2650tlr
noncomputable def c2650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf803ec0f833ec3083c20c0b302030b3c2
noncomputable def c2650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c3c3f83fecffb0c3
noncomputable def c2650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2650trl c2650trr
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2650t⟩
theorem c2650tll_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tll.values = true := by
  decide +kernel
theorem c2650tlr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tlr.values = true := by
  decide +kernel
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c2650tll c2650tlr (by decide +kernel) c2650tll_closed c2650tlr_closed
theorem c2650trl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650trl.values = true := by
  decide +kernel
theorem c2650trr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650trr.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2650trl c2650trr (by decide +kernel) c2650trl_closed c2650trr_closed
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 483833297
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f700fd0fc0400c1c03040f01c3c04300c000c030300c004cf01
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0cc3c3c03f8c00300f0cc3c2000f803c2c0008c002c0f0800fe
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 483833457
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f700fd3fc0400c1c03040f01c3c04303c000c030303c007cf01
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c3f0f0c00fec03f803c3c0f0bc3c2c000bc00200f08003e
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 483833477
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f400020030700c1003f70f01f3c04303c000c0303003c04ff01
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c3f0f0c00fec03f803c3c0f0bc3c2f0008f00200f08003e
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 3043993217
noncomputable def c2654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200f40fd0ff430100c0c3000040c1
noncomputable def c2654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c30f0803e000c3c3
noncomputable def c2654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2654tl c2654tr
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2654t⟩
theorem c2654tl_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tl.values = true := by
  decide +kernel
theorem c2654tr_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tr.values = true := by
  decide +kernel
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2654tl c2654tr (by decide +kernel) c2654tl_closed c2654tr_closed
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 4323993217
noncomputable def c2655t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00f08003e00f0c00c1000c0303003c0400fd
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2655t⟩
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655t.values = true := by
  decide +kernel
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 8163993217
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc03010304f3000c0c300cc0cf0
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c33e03083c200f83c3
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 15843993217
noncomputable def c2657t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03c2000f803c300304303d000c0303003c0400fd
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2657t⟩
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657t.values = true := by
  decide +kernel
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 484313217
noncomputable def c2658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c300f833e03080fd0ff43c20c04cf03fc033000c0c303cc00c1
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2658t⟩
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  decide +kernel
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 485113237
noncomputable def c2659tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c2659tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf010304301cf30fcccc070cc3330f0c0c3330c03303cc
noncomputable def c2659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2659tll c2659tlr
noncomputable def c2659trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203c83fdcff70f203f433dccf73c133043c13f070fd
noncomputable def c2659trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c2659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2659trl c2659trr
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2659t⟩
theorem c2659tll_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tll.values = true := by
  decide +kernel
theorem c2659tlr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tlr.values = true := by
  decide +kernel
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2659tll c2659tlr (by decide +kernel) c2659tll_closed c2659tlr_closed
theorem c2659trl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659trl.values = true := by
  decide +kernel
theorem c2659trr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659trr.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2659trl c2659trr (by decide +kernel) c2659trl_closed c2659trr_closed
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 485113257
noncomputable def c2660tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c2660tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dcf0703d0cf40c10c073013c070c1
noncomputable def c2660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c2660tll c2660tlr
noncomputable def c2660trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc8032c3f43fdcff4332
noncomputable def c2660trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c30cf80fe0ffb0c3
noncomputable def c2660tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2660trl c2660trr
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2660t⟩
theorem c2660tll_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tll.values = true := by
  decide +kernel
theorem c2660tlr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tlr.values = true := by
  decide +kernel
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c2660tll c2660tlr (by decide +kernel) c2660tll_closed c2660tlr_closed
theorem c2660trl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660trl.values = true := by
  decide +kernel
theorem c2660trr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660trr.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2660trl c2660trr (by decide +kernel) c2660trl_closed c2660trr_closed
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 485113277
noncomputable def c2661tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c2661tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f70c1cc04f01030433d
noncomputable def c2661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c2661tll c2661tlr
noncomputable def c2661trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ecfc803ec0fb0f2c0cb33203c83f2
noncomputable def c2661trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c3c3fb3fe030ccc3
noncomputable def c2661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2661trl c2661trr
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2661t⟩
theorem c2661tll_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tll.values = true := by
  decide +kernel
theorem c2661tlr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tlr.values = true := by
  decide +kernel
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c2661tll c2661tlr (by decide +kernel) c2661tll_closed c2661tlr_closed
theorem c2661trl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661trl.values = true := by
  decide +kernel
theorem c2661trr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661trr.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2661trl c2661trr (by decide +kernel) c2661trl_closed c2661trr_closed
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 3045273217
noncomputable def c2662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d03f40c100c0c300c0403d
noncomputable def c2662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c03e3ff40f20fc80c3
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2662t⟩
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tl.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tr.values = true := by
  decide +kernel
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 5605273217
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd03c0400c1003f43001000c03030000073001
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c000f0033c0003300c803f2000f803c3
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 8165273217
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf43010304c3d3cc0cf000c0c300cc0ff0
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c33e0f0c0cf03c83f233f43fd3ff403e
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 9445273217
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00f80f20fc83c333f4c3d03f430100c0c300304ffd
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 15845273217
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00f80f20fc83c333f4c3d03f430100c0c300304ffd
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 18405273217
noncomputable def c2667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc80fd33f4ffd0304c3d00c0c300c07c3d
noncomputable def c2667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff00c3c330fccff
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tl.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tr.values = true := by
  decide +kernel
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 23525273217
noncomputable def c2668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00f80f20fc83c333f4c3d03f430100c0c300304ffd
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2668t⟩
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  decide +kernel
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 24805273217
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00f80f20fc83c333f4c3d03f430100c0c300304ffd
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 485433257
noncomputable def c2670tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdc03f400c13fc07ff01c03040f01c3c04f00c000c03030f0007cf01
noncomputable def c2670tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0fc3c30c3fb30fe00f0f03f2f0fcbf0320c0c8f03200fc8003e
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2670t⟩
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670tl.values = true := by
  decide +kernel
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670tr.values = true := by
  decide +kernel
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 485433277
noncomputable def c2671t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f803c300fc8f032fc0c8003ef00c800c1003f4f00c000c0303003c073032
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2671t⟩
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 2) c2671t.values = true := by
  decide +kernel
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 485433297
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f40f0100304f001000c030303c033f001
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c30fef000c03f2cc0c8f032fc0c8003e
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 2) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 2) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 2) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 485433337
noncomputable def c2673t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f803c3003f403f2000f8f00c03c04000c000c030300c03000c1
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2673t⟩
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 2) c2673t.values = true := by
  decide +kernel
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 485433457
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3000f830fefc0cb30323c0c803f2003f40f0100304f03c000c03030fc007c032
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 485433477
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe00f0ff03200fc8003e03c0400c1000c030303c0f000fd
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 485433537
noncomputable def c2676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff0fffc0cff0f3fc03ff030fc3c3f00ff0000c030303c0f003fc
noncomputable def c2676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff803c300ff833fe03ff80ff2000f800fd003040fc100fc830fe
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2676t⟩
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tl.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tr.values = true := by
  decide +kernel
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 485433577
noncomputable def c2677t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c03f2000f830fe03c0400c1000c030303c0f000fd
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2677t⟩
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677t.values = true := by
  decide +kernel
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 3045593217
noncomputable def c2678tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1000cf257200034cd515000070d0003ca1004001728401b580001c370dc7ce9b8c37cf3a6e20340003000000000c00424000300c37007a5e000000c401
noncomputable def c2678tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1172e8f0e945c7bfc3a5cc07a65ddf78cf3ce9519877bfb5730ce997744453d2671f78007ce9517001e0690048fa5d14013fe974511196a99c7de07cf3a5
noncomputable def c2678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 276207429) c2678tll c2678tlr
noncomputable def c2678trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x3a5ca1311100350fc00033ca134660d3b749cc077b7fe000697284c013a5d12a730ceede3801033d12a0040002439c80000d1e00469744a919a997daa
noncomputable def c2678trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x26f47ceee39bdcf3bb8c445effa9b9bdce9e25c446e8fa9b45ca65ab0e6b401de6345c0d3d20c4463e9c5f111007694c444769c5f111ffa717e6f47a7897
noncomputable def c2678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 166228711503) c2678trl c2678trr
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 75618821109) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 2 6 0x7bfffa8facf31f3ceece91e9a65ba31de1dae976970d30cf007003000), (unpackWindows 9 2 6 0x9bd7309ad46672045c111004000), c2678t⟩
theorem c2678tll_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tll.values = true := by
  decide +kernel
theorem c2678tlr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tlr.values = true := by
  decide +kernel
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 276207429) c2678tll c2678tlr (by decide +kernel) c2678tll_closed c2678tlr_closed
theorem c2678trl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678trl.values = true := by
  decide +kernel
theorem c2678trr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678trr.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 166228711503) c2678trl c2678trr (by decide +kernel) c2678trl_closed c2678trr_closed
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 75618821109) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 4325593217
noncomputable def c2679tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x926c9b14002000379d2454000de75515000379d0000000c80400049a82010000000060004380001808a8e00006000000de8201
noncomputable def c2679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x801be289515000038e0008d9362880023e4d8a2545437c9b14002000038e545526c9b140020df26c5245437c9b14915000038e
noncomputable def c2679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 624189712069) c2679tll c2679tlr
noncomputable def c2679trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8aa2d9364ac0003e4d413000001bd04c048b64d92b245401be329515006f8ca5454d9363289153e4d8ca5454f936328000364d413
noncomputable def c2679trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22a8800353f012237c94de2a88df25370122000d4fc048c9b25378aa2f9364ac048806f92b8aa201be4ae2a8c9b2537
noncomputable def c2679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19526900011) c2679trl c2679trr
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 624169375946) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x37ca4d9006f7c9ad9340018000), (unpackWindows 6 3 5 0x22a88091545448a80020000), c2679t⟩
theorem c2679tll_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tll.values = true := by
  decide +kernel
theorem c2679tlr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tlr.values = true := by
  decide +kernel
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 624189712069) c2679tll c2679tlr (by decide +kernel) c2679tll_closed c2679tlr_closed
theorem c2679trl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679trl.values = true := by
  decide +kernel
theorem c2679trr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679trr.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19526900011) c2679trl c2679trr (by decide +kernel) c2679trl_closed c2679trr_closed
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 624169375946) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 15845593217
noncomputable def c2680t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc03f2000f803c300304f03d000c0303003c0400fd
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2680t⟩
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680t.values = true := by
  decide +kernel
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 485913237
noncomputable def c2681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c2681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf010304301cf30fcccc070cc3330f0c0c3330c03303cc
noncomputable def c2681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2681tll c2681tlr
noncomputable def c2681trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203c83fdcff70f203f433dccf73c133043c13f070fd
noncomputable def c2681trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c2681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2681trl c2681trr
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2681t⟩
theorem c2681tll_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tll.values = true := by
  decide +kernel
theorem c2681tlr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tlr.values = true := by
  decide +kernel
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2681tll c2681tlr (by decide +kernel) c2681tll_closed c2681tlr_closed
theorem c2681trl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681trl.values = true := by
  decide +kernel
theorem c2681trr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681trr.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2681trl c2681trr (by decide +kernel) c2681trl_closed c2681trr_closed
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 485913257
noncomputable def c2682tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c303f0cfc0ff003c30f000c0c303cc0cf0
noncomputable def c2682tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1c0f70c10f073c1cc04f013f330010c040c1
noncomputable def c2682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2682tll c2682tlr
noncomputable def c2682trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc833203cb0f20ff73fdccf40fdc3f4032
noncomputable def c2682trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3fe0cf80fec3f80c3
noncomputable def c2682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2682trl c2682trr
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2682t⟩
theorem c2682tll_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tll.values = true := by
  decide +kernel
theorem c2682tlr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tlr.values = true := by
  decide +kernel
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2682tll c2682tlr (by decide +kernel) c2682tll_closed c2682tlr_closed
theorem c2682trl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682trl.values = true := by
  decide +kernel
theorem c2682trr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682trr.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2682trl c2682trr (by decide +kernel) c2682trl_closed c2682trr_closed
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 485913277
noncomputable def c2683tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30ff03030f0c33c03f000c0c303cc33f0
noncomputable def c2683tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4fc10cf733dc3043c1cc04f0103073c1
noncomputable def c2683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c2683tll c2683tlr
noncomputable def c2683trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cf83f2cfc803eccc80f20ff73fdc0cb0f2
noncomputable def c2683trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c303fb0fe0ffb0c3
noncomputable def c2683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2683trl c2683trr
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2683t⟩
theorem c2683tll_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tll.values = true := by
  decide +kernel
theorem c2683tlr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tlr.values = true := by
  decide +kernel
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c2683tll c2683tlr (by decide +kernel) c2683tll_closed c2683tlr_closed
theorem c2683trl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683trl.values = true := by
  decide +kernel
theorem c2683trr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683trr.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2683trl c2683trr (by decide +kernel) c2683trl_closed c2683trr_closed
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 486073237
noncomputable def c2684tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c2684tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf010304301cf30fcccc070cc3330f0c0c3330c03303cc
noncomputable def c2684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2684tll c2684tlr
noncomputable def c2684trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203c83fdcff70f203f433dccf73c133043c13f070fd
noncomputable def c2684trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c2684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2684trl c2684trr
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2684t⟩
theorem c2684tll_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tll.values = true := by
  decide +kernel
theorem c2684tlr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tlr.values = true := by
  decide +kernel
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2684tll c2684tlr (by decide +kernel) c2684tll_closed c2684tlr_closed
theorem c2684trl_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684trl.values = true := by
  decide +kernel
theorem c2684trr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684trr.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2684trl c2684trr (by decide +kernel) c2684trl_closed c2684trr_closed
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 486073257
noncomputable def c2685tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc004f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c2685tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf4fc1c0f433dc3043c1cc04f0103073c1
noncomputable def c2685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c2685tll c2685tlr
noncomputable def c2685trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb0f20fcb3f200c8332c3f43fdcff40f2
noncomputable def c2685trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c303fb0fe0ffb0c3
noncomputable def c2685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2685trl c2685trr
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2685t⟩
theorem c2685tll_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tll.values = true := by
  decide +kernel
theorem c2685tlr_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tlr.values = true := by
  decide +kernel
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c2685tll c2685tlr (by decide +kernel) c2685tll_closed c2685tlr_closed
theorem c2685trl_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685trl.values = true := by
  decide +kernel
theorem c2685trr_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685trr.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2685trl c2685trr (by decide +kernel) c2685trl_closed c2685trr_closed
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 486073277
noncomputable def c2686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c2686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f433dccf40fd0f073c103070c13304fc1
noncomputable def c2686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c2686tll c2686tlr
noncomputable def c2686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb3f200fb03e03cb0f2cff7032ccc83f2
noncomputable def c2686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c303fb0fe0ffb0c3
noncomputable def c2686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2686trl c2686trr
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2686t⟩
theorem c2686tll_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tll.values = true := by
  decide +kernel
theorem c2686tlr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tlr.values = true := by
  decide +kernel
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c2686tll c2686tlr (by decide +kernel) c2686tll_closed c2686tlr_closed
theorem c2686trl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686trl.values = true := by
  decide +kernel
theorem c2686trr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686trr.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2686trl c2686trr (by decide +kernel) c2686trl_closed c2686trr_closed
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 547513237
noncomputable def c2687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0cfc0ff003c30f000c303030c0cf0
noncomputable def c2687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304fcc03070c133303cc30300ccc3333cc
noncomputable def c2687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2687tll c2687tlr
noncomputable def c2687trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8302cc08f02c3f43fdcf04fc103f73fd
noncomputable def c2687trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff83c3cf0f0fe0cfb33e03f83fe
noncomputable def c2687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2687trl c2687trr
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2687t⟩
theorem c2687tll_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tll.values = true := by
  decide +kernel
theorem c2687tlr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tlr.values = true := by
  decide +kernel
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2687tll c2687tlr (by decide +kernel) c2687tll_closed c2687tlr_closed
theorem c2687trl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687trl.values = true := by
  decide +kernel
theorem c2687trr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687trr.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2687trl c2687trr (by decide +kernel) c2687trl_closed c2687trr_closed
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 547513257
noncomputable def c2688tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c0fc33f03fc30f000c0c3003c0cf0
noncomputable def c2688tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f73c13f070c13f3300103043c1
noncomputable def c2688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2688tll c2688tlr
noncomputable def c2688trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ecc08f0200f8002c3f43fdcff4302
noncomputable def c2688trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f3fe03fb0fe0ff8cc3
noncomputable def c2688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2688trl c2688trr
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2688t⟩
theorem c2688tll_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tll.values = true := by
  decide +kernel
theorem c2688tlr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tlr.values = true := by
  decide +kernel
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2688tll c2688tlr (by decide +kernel) c2688tll_closed c2688tlr_closed
theorem c2688trl_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688trl.values = true := by
  decide +kernel
theorem c2688trr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688trr.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2688trl c2688trr (by decide +kernel) c2688trl_closed c2688trr_closed
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 547513277
noncomputable def c2689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc30f000c0c3003c0cf0
noncomputable def c2689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f73c13f070c13330fcc03043c1
noncomputable def c2689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2689tll c2689tlr
noncomputable def c2689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8f0200f83020ff73fdc00b302
noncomputable def c2689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3feccf80fec3fb3fe
noncomputable def c2689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2689trl c2689trr
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2689t⟩
theorem c2689tll_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tll.values = true := by
  decide +kernel
theorem c2689tlr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tlr.values = true := by
  decide +kernel
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2689tll c2689tlr (by decide +kernel) c2689tll_closed c2689tlr_closed
theorem c2689trl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689trl.values = true := by
  decide +kernel
theorem c2689trr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689trr.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2689trl c2689trr (by decide +kernel) c2689trl_closed c2689trr_closed
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 547673237
noncomputable def c2690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303000cc030cf000c303030c0ff0
noncomputable def c2690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3073ccc330ccc0f30fcc
noncomputable def c2690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2690tll c2690tlr
noncomputable def c2690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc083fdcf040fdc3f73fd
noncomputable def c2690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fec0f833eccf83fe
noncomputable def c2690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2690trl c2690trr
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2690t⟩
theorem c2690tll_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tll.values = true := by
  decide +kernel
theorem c2690tlr_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tlr.values = true := by
  decide +kernel
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2690tll c2690tlr (by decide +kernel) c2690tll_closed c2690tlr_closed
theorem c2690trl_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690trl.values = true := by
  decide +kernel
theorem c2690trr_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690trr.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2690trl c2690trr (by decide +kernel) c2690trl_closed c2690trr_closed
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 547673257
noncomputable def c2691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdcf0703dc30700103043c13f30c0c3330cf000c0c303fc0001
noncomputable def c2691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30ffb33e03f8cc300fb3023c080020ff73fd0c0833e
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2691t⟩
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tl.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tr.values = true := by
  decide +kernel
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 547673277
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff70fd0ff73c1c3043c103f40013330fcc3fc003030c0cf030300c1
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30ff80fec3fb3fe0cf803ec0fb302c0083023c0b33e
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 547673297
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fd00008c3c100f0703c1003f4c00100304300c000c030300000700c1
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0cc3c3c03f8c00300f0c3f02000fb0f020c0080f0233c0800fe
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 547673457
noncomputable def c2694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0400fdc030403c1c0f0700013c004303c000c030300000400c1
noncomputable def c2694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0fc3c3003fb00fe00f0fcf023fc080f020000bc002c3c08003e
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2694t⟩
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tl.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tr.values = true := by
  decide +kernel
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 547673477
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f700fd00f0703c1f0f07c00100304303c000c030300000700c1
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0fc3c3003fb00fe00f0fcf023fc080f02c0008f002c3c08003e
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 547833237
noncomputable def c2696tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc003300c3030cf000c303030c0ff0
noncomputable def c2696tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c13304fcc33303cccf300c1
noncomputable def c2696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2696tll c2696tlr
noncomputable def c2696trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2030b0c20f0b3020ff73fd0c08f02
noncomputable def c2696trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fec0f833eccf83fe
noncomputable def c2696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2696trl c2696trr
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2696t⟩
theorem c2696tll_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tll.values = true := by
  decide +kernel
theorem c2696tlr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tlr.values = true := by
  decide +kernel
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2696tll c2696tlr (by decide +kernel) c2696tll_closed c2696tlr_closed
theorem c2696trl_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696trl.values = true := by
  decide +kernel
theorem c2696trr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696trr.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2696trl c2696trr (by decide +kernel) c2696trl_closed c2696trr_closed
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 547833257
noncomputable def c2697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x83fdcff40fdc30703dc3f70013330fcc3fc003030c0cf030300c1
noncomputable def c2697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30ffb33e03f8cc300f83c2cf080c2cc08f02c30833e
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2697t⟩
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tl.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tr.values = true := by
  decide +kernel
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 547833277
noncomputable def c2698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc08002c0083fd03f70fdcff40c13330fcc3fc003030c0cf030330c1
noncomputable def c2698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c3fe03fb0fecff833e00fb03e0f08f02030b0c2cf0b33e
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2698t⟩
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tl.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tr.values = true := by
  decide +kernel
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 547833297
noncomputable def c2699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0080f020000b00023000b00c1003f4300c000c030300030700fd
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0cc3c3c03f8c00300f0cc3c2000f803c233c083f02c0f0800fe
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2699t⟩
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tl.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 547833457
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00080f02c03f40002c000800c1c0304303c000c030303c00400fd
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c3f0f0c00fec03f803c3c0f0bc3c2f3c08ff0200f08003e
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 547833477
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0080f020000b0002f000b00c1003f4303c000c030300030700fd
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c3f0f0c00fec03f803c3c0f0bc3c2f3c08ff0200f08003e
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 548313217
noncomputable def c2702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83c30ff430200f8ff00304f3000c0c3033c00fd
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2702t⟩
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  decide +kernel
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 549273237
noncomputable def c2703tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4626400002831629600000a0c64a5800002830789900000a0c0043400000c01638d000003000000000000c00a58a000003008992800000c01938d00000300
noncomputable def c2703tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x89928376159d0a58a0000d67489928000359d0a58a0dd856740006dd85d8541629b761761504627dd85d8520789f003761504627c00dd8541929b76176150
noncomputable def c2703tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132626276376904) c2703tlll c2703tllr
noncomputable def c2703tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x31005929676174a841e265d85d2a11189976174a841e26400dd2a11189900374a848992a176159d1629600374a8464a5800dd2a11629676174a84
noncomputable def c2703tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1c00dd8946264e0000dd3558a45d85d892592917617624946264000338a400040000dd3558a58000338a592960000ce291e264000338a4a58e0000dd35
noncomputable def c2703tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 32046015009) c2703tlrl c2703tlrr
noncomputable def c2703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182014369617524) c2703tll c2703tlr
noncomputable def c2703trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x37541c0801e285d85d7d2918a176175f4000085d207028992a176175b401e20dd85d7d64a4400dd8944000085d85d6d2962a176175b4a4620dd85d7d
noncomputable def c2703trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x78a17527d9a264a85d4915a296283754456a264a0dd5115a2962a17546d1a264a85d51b46296380000343a264e00000d0e0000217546c78a58a85d4915a
noncomputable def c2703trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17179872526) c2703trll c2703trlr
noncomputable def c2703trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0xdd504c01e285d859762918a176165d800007617480329188000365d801e20dd859760078837547d98a4620dd51f6600788000365d8a4620dd85976
noncomputable def c2703trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64a45d85d522d18990037543b0001dd85d522d62917617548b58a5800dd50ed92960037543b64a59d85d48ac78997617522b46265d85d48ac78990037543b
noncomputable def c2703trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 389873342566955) c2703trrl c2703trrr
noncomputable def c2703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 180743059054438) c2703trl c2703trr
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 389849890120273) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x85d8437617617400dd0000c0000), (unpackWindows 15 3 6 0xa4620078918991e265929658a59929158a46264e2963a264a296280007000100000), c2703t⟩
theorem c2703tlll_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tlll.values = true := by
  decide +kernel
theorem c2703tllr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tllr.values = true := by
  decide +kernel
theorem c2703tll_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132626276376904) c2703tlll c2703tllr (by decide +kernel) c2703tlll_closed c2703tllr_closed
theorem c2703tlrl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tlrl.values = true := by
  decide +kernel
theorem c2703tlrr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tlrr.values = true := by
  decide +kernel
theorem c2703tlr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 32046015009) c2703tlrl c2703tlrr (by decide +kernel) c2703tlrl_closed c2703tlrr_closed
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182014369617524) c2703tll c2703tlr (by decide +kernel) c2703tll_closed c2703tlr_closed
theorem c2703trll_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trll.values = true := by
  decide +kernel
theorem c2703trlr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trlr.values = true := by
  decide +kernel
theorem c2703trl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17179872526) c2703trll c2703trlr (by decide +kernel) c2703trll_closed c2703trlr_closed
theorem c2703trrl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trrl.values = true := by
  decide +kernel
theorem c2703trrr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trrr.values = true := by
  decide +kernel
theorem c2703trr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 389873342566955) c2703trrl c2703trrr (by decide +kernel) c2703trrl_closed c2703trrr_closed
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 180743059054438) c2703trl c2703trr (by decide +kernel) c2703trl_closed c2703trr_closed
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 389849890120273) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 549273257
noncomputable def c2704tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30032003f700fd3cf0433c1ccf07f3c1003043001cc007300c000c030303000700c1
noncomputable def c2704tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3c3c0f0cc3c3f03f8003e303f803c33fcc83f32cfcc8cf3203ccb0f32f3ccbff32
noncomputable def c2704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2704tl c2704tr
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2704t⟩
theorem c2704tl_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704tl.values = true := by
  decide +kernel
theorem c2704tr_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704tr.values = true := by
  decide +kernel
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2704tl c2704tr (by decide +kernel) c2704tl_closed c2704tr_closed
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 549273277
noncomputable def c2705t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f803c3300c80f32000f800c10cf07300c000c03030cc00400fd
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2705t⟩
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705t.values = true := by
  decide +kernel
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 549273297
noncomputable def c2706tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f400c10cf073001000c03030cc030f001
noncomputable def c2706tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc0fe3000c0f32f00c83032cc0c8003e
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2706t⟩
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tl.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tr.values = true := by
  decide +kernel
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 549273337
noncomputable def c2707t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe00f0c00fd03cc8003ecc03000c1000c030303003033c1
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2707t⟩
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707t.values = true := by
  decide +kernel
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 549273357
noncomputable def c2708tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0c0c3c03cf0cc0303330000c030300f0c03f30
noncomputable def c2708tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0400c10cf0733cccfc3330cccf3333fcc
noncomputable def c2708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c2708tll c2708tlr
noncomputable def c2708trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3e00ff40f32000f800fd330f4c33d33cf40cfd
noncomputable def c2708trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c3cc300f0ccffe303f8ccfe30ff830c3
noncomputable def c2708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c2708trl c2708trr
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2708t⟩
theorem c2708tll_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708tll.values = true := by
  decide +kernel
theorem c2708tlr_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708tlr.values = true := by
  decide +kernel
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c2708tll c2708tlr (by decide +kernel) c2708tll_closed c2708tlr_closed
theorem c2708trl_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708trl.values = true := by
  decide +kernel
theorem c2708trr_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708trr.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c2708trl c2708trr (by decide +kernel) c2708trl_closed c2708trr_closed
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 549273377
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f433c10ff073fcccc33333cc003073ff0ccfc03ff0cc3c000300c0c330300cfc3300c
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0c33c303f0ccffe303f8c3fe00f0c0f3e300f8c33e03cc8c3fd03ff4cffd000f8cf3e
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 549273457
noncomputable def c2710t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f803c303cc8c032f00c8003e0cf04f00100307303c000c03030cc00400fd
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2710t⟩
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710t.values = true := by
  decide +kernel
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 549273477
noncomputable def c2711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3000f8c0fe3c0c8c032f00c80f320cf07f00100307303c000c03030cc00400fd
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2711t⟩
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711t.values = true := by
  decide +kernel
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 549273537
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffccfff330fc30ff333fc0ffc3303c000c030300cfc0c0fc
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c303f0cc0fe30ff8cffe03ff40f320cf043fc1003f4003e
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 549273557
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd303f433c1cfff000c10ff07303ccc3f033f0000c030300ffc333fc
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c3fc333ff803c30cf0c0f3e303f80f3203ff4cffd000f8c3fe
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 549273577
noncomputable def c2714t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c0f32000f8c0fe0030433c1000c03030cc0f000fd
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2714t⟩
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714t.values = true := by
  decide +kernel
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 549433257
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03203cc83032c03f700323c0c800c1c0307f00c000c03030f000400fd
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0fc3c33c3fbf0fe00f0f33f2fcfcbff32f3cc8ff320cfc8003e
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200498) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200498) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 549433277
noncomputable def c2716t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f803c30cfcbf03203cc8003ecc0c800fdf00cbf00c000c0303000304f032
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2716t⟩
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716t.values = true := by
  decide +kernel
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 549433297
noncomputable def c2717t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00300f0c003e03cc833f23c3f800fd3c0cbf00c000c0303000307f032
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2717t⟩
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 2) c2717t.values = true := by
  decide +kernel
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 549433337
noncomputable def c2718t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fe00f0c33f2003f40f32000f8f00cfc030000c000c030300c03000c1
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2718t⟩
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 2) c2718t.values = true := by
  decide +kernel
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 549433457
noncomputable def c2719t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3000f8f0fe03cc8f032fc0c833f2f00c800c1003f7f03c000c03030fc0073032
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2719t⟩
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719t.values = true := by
  decide +kernel
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 549433477
noncomputable def c2720t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fe00f0c0f320cfc8003e0030400fd000c03030fc0f3f032
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2720t⟩
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720t.values = true := by
  decide +kernel
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 549433537
noncomputable def c2721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff0fffcfcff033fc3cff00ffcfc3f030fc3c3f00ff0000c03030fc0f003fc
noncomputable def c2721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffe00f0cf3fe3c3f803fe03ff833f20ffc800fd003040fc103cc8003e
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2721t⟩
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 2) c2721tl.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 2) c2721tr.values = true := by
  decide +kernel
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 2) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 549433577
noncomputable def c2722t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c33f2000f8f0fe0030400fd000c03030fc0f00f32
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2722t⟩
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722t.values = true := by
  decide +kernel
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 549913237
noncomputable def c2723tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff0c3c0cf00fc33303cc0c3000c30300cc00f0
noncomputable def c2723tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f330cc33303cccc30f0cc030c0c0c300cc
noncomputable def c2723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c2723tll c2723tlr
noncomputable def c2723trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb0fd0ff73fdcf04fc1c304cc10f040fd
noncomputable def c2723trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c3fecff83c3ccf80fe00fb03e0cfb0fe
noncomputable def c2723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2723trl c2723trr
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2723t⟩
theorem c2723tll_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tll.values = true := by
  decide +kernel
theorem c2723tlr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tlr.values = true := by
  decide +kernel
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c2723tll c2723tlr (by decide +kernel) c2723tll_closed c2723tlr_closed
theorem c2723trl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723trl.values = true := by
  decide +kernel
theorem c2723trr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723trr.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2723trl c2723trr (by decide +kernel) c2723trl_closed c2723trr_closed
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 549913257
noncomputable def c2724tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c300cccfc0ff030330f033c0f3000c0c3003c03f0
noncomputable def c2724tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f43c1cf04fc1cc040c13330fccc0070c1
noncomputable def c2724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2724tll c2724tlr
noncomputable def c2724trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803eccc8f3203cb3fd00cb0fdccf40fd0ff4332
noncomputable def c2724trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c2724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2724trl c2724trr
noncomputable def c2724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2724tl c2724tr
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2724t⟩
theorem c2724tll_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tll.values = true := by
  decide +kernel
theorem c2724tlr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tlr.values = true := by
  decide +kernel
theorem c2724tl_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2724tll c2724tlr (by decide +kernel) c2724tll_closed c2724tlr_closed
theorem c2724trl_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724trl.values = true := by
  decide +kernel
theorem c2724trr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724trr.values = true := by
  decide +kernel
theorem c2724tr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2724trl c2724trr (by decide +kernel) c2724trl_closed c2724trr_closed
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2724tl c2724tr (by decide +kernel) c2724tl_closed c2724tr_closed
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 549913277
noncomputable def c2725tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff030300f000c0c303cc30f0
noncomputable def c2725tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0f073c13f040c1c330ccc3f330c1
noncomputable def c2725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2725tll c2725tlr
noncomputable def c2725trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3ccb0f2cfc83320ff73fdc0cb332
noncomputable def c2725trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff83c3cf0f0fe0cfb33e03f83fe
noncomputable def c2725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2725trl c2725trr
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2725t⟩
theorem c2725tll_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tll.values = true := by
  decide +kernel
theorem c2725tlr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tlr.values = true := by
  decide +kernel
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2725tll c2725tlr (by decide +kernel) c2725tll_closed c2725tlr_closed
theorem c2725trl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725trl.values = true := by
  decide +kernel
theorem c2725trr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725trr.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2725trl c2725trr (by decide +kernel) c2725trl_closed c2725trr_closed
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 550073217
noncomputable def c2726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83c30ff433200f8ff00304f3000c0c3033c00fd
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2726t⟩
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  decide +kernel
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 739353237
noncomputable def c2727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcf0fd00fb3f3c307ccc030700c00c0c3033300fd
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2727t⟩
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  decide +kernel
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 739513257
noncomputable def c2728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0040c1c304ccc00c0c30f033ccc
noncomputable def c2728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f400200fbcf3
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2728t⟩
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tl.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tr.values = true := by
  decide +kernel
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 739673257
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f700103070c13333ccc00c0c30f030001
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f400200fbcf3
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 739833257
noncomputable def c2730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0040c1c304ccc00c0c30f033ccc
noncomputable def c2730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f400200fbcf3
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2730t⟩
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tl.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tr.values = true := by
  decide +kernel
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 739993257
noncomputable def c2731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c2731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3000803e00cfcf3
noncomputable def c2731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2731tl c2731tr
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2731t⟩
theorem c2731tl_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tl.values = true := by
  decide +kernel
theorem c2731tr_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tr.values = true := by
  decide +kernel
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2731tl c2731tr (by decide +kernel) c2731tl_closed c2731tr_closed
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 740313257
noncomputable def c2732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f30700103070c1f030ccc00c303030c3ccc
noncomputable def c2732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f300fb03e03f70fd0008cf3
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2732t⟩
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tl.values = true := by
  decide +kernel
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tr.values = true := by
  decide +kernel
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 740473257
noncomputable def c2733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f700103070c13333ccc00c0c30f030001
noncomputable def c2733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f400200fbcf3
noncomputable def c2733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2733tl c2733tr
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2733t⟩
theorem c2733tl_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tl.values = true := by
  decide +kernel
theorem c2733tr_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tr.values = true := by
  decide +kernel
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2733tl c2733tr (by decide +kernel) c2733tl_closed c2733tr_closed
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 740793257
noncomputable def c2734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c2734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3000803e00cfcf3
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2734t⟩
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  decide +kernel
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 741113257
noncomputable def c2735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0040c1c304ccc00c0c30f033ccc
noncomputable def c2735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f403200fbcf3
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2735t⟩
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tl.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tr.values = true := by
  decide +kernel
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 741273257
noncomputable def c2736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c0103070c13333ccc00c0c30f033001
noncomputable def c2736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300f8cf3c3f4032c0cbcf3
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2736t⟩
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tl.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tr.values = true := by
  decide +kernel
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 741433257
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300f8cf300c8c32f0cbcf3
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 741913257
noncomputable def c2738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c30700103043c13330c0cf0300f000c0c30c3c3ccc
noncomputable def c2738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcc03e03fb0fdc0f40fd00cb0fe
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2738t⟩
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tl.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tr.values = true := by
  decide +kernel
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 742073257
noncomputable def c2739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0040c1c304ccc00c0c30f033ccc
noncomputable def c2739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f403200fbcf3
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2739t⟩
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tl.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tr.values = true := by
  decide +kernel
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c2740M : Machine 4 := unpackMachine4 742233257
noncomputable def c2740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cb3fd00c80fdc30703dc3f70013f33fcc333003030c3c0cf3300c1
noncomputable def c2740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3cfffe33cc3f3cff803e0ff8ff20fcb3f2ffc8ffe
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2740t⟩
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tl.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tr.values = true := by
  decide +kernel
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 742393257
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f700103070c1f030ccc00c0c303033ccc
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf300c803e03cfcf3
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 739353277
noncomputable def c2742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc03ec0fb3f303f40c1c304ccc00c0c30f3330fd
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2742t⟩
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  decide +kernel
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 3299353397
noncomputable def c2743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c03e0fcc0c100c0c3033300fd
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2743t⟩
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  decide +kernel
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 16099353397
noncomputable def c2744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdf3300c100c0c3033330c1
noncomputable def c2744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcff3c0f83f3cfcfff3
noncomputable def c2744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2744tl c2744tr
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2744t⟩
theorem c2744tl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tl.values = true := by
  decide +kernel
theorem c2744tr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tr.values = true := by
  decide +kernel
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2744tl c2744tr (by decide +kernel) c2744tl_closed c2744tr_closed
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 10979353437
noncomputable def c2745tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d5edddf70000cb777dc0003201b7700f57806ddc04d5e01b7700f57b777dc03d52000ead2a9a800048c04ea00012327548000180000000006013548000180011600006013548003ab4
noncomputable def c2745tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaa6adddd3b007adf774ecaa6a01b53b1354eefbadc01ea01b53b007ab7774ec000fbbeeb70f548dbbadc4d5236eeb700098003adc4d5f7ddf70000cdf77dc0000e36eeb70f54eefbadc
noncomputable def c2745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054380359104) c2745tll c2745tlr
noncomputable def c2745trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ea36c1e9aa9a8db07a6000800016380000dbbbe50001bbeef940006ef0c9e01ebbbeeef407a8dbbbbdaa6a36eeef413a80036a50000000c806a9a80036a50008000eeb6a9aeefbbbd
noncomputable def c2745trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3d537dde15d354df778574d52ddde15c003b7778573d52ddde15c003df778574d5201b615c00000779933d5201b615c0003777383aa6bbbc1e980000db0cce00017ddce0c009806d857
noncomputable def c2745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32999671718) c2745trl c2745trr
noncomputable def c2745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927791404268) c2745tl c2745tr
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bbec6dddf776eee01b40018000), (unpackWindows 9 3 5 0x275aa6a03d4009a6a93d52001c0020000), c2745t⟩
theorem c2745tll_closed : every (GhostNGram.checkLocal c2745M c2745S 2) c2745tll.values = true := by
  decide +kernel
theorem c2745tlr_closed : every (GhostNGram.checkLocal c2745M c2745S 2) c2745tlr.values = true := by
  decide +kernel
theorem c2745tl_closed : every (GhostNGram.checkLocal c2745M c2745S 2) c2745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054380359104) c2745tll c2745tlr (by decide +kernel) c2745tll_closed c2745tlr_closed
theorem c2745trl_closed : every (GhostNGram.checkLocal c2745M c2745S 2) c2745trl.values = true := by
  decide +kernel
theorem c2745trr_closed : every (GhostNGram.checkLocal c2745M c2745S 2) c2745trr.values = true := by
  decide +kernel
theorem c2745tr_closed : every (GhostNGram.checkLocal c2745M c2745S 2) c2745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32999671718) c2745trl c2745trr (by decide +kernel) c2745trl_closed c2745trr_closed
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 2) c2745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927791404268) c2745tl c2745tr (by decide +kernel) c2745tl_closed c2745tr_closed
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 23779353437
noncomputable def c2746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff000c1fc3f033fc3cff3f03c0c3f3f030000c030303c0f0f0fc
noncomputable def c2746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffffffe00fcc33ff03ff83ffe3c3f7f0fd000f8fffe
noncomputable def c2746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2746tl c2746tr
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2746t⟩
theorem c2746tl_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746tl.values = true := by
  decide +kernel
theorem c2746tr_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746tr.values = true := by
  decide +kernel
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2746tl c2746tr (by decide +kernel) c2746tl_closed c2746tr_closed
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 4579353457
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c1f0f7cfc00c0c3033f00c1
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333f3f300fb03e0fccff3
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 5859353457
noncomputable def c2748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc307c3d03f7cfc00c0c3033f00c1
noncomputable def c2748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333cff300cc3f3cfcfff3
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2748t⟩
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  decide +kernel
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 8419353457
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304cfcf3f00c1ccf0f3c00c0c300cf3f3c
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3f33fcfff300fb03ef0f40fdc3f43f3
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 9699353457
noncomputable def c2750tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x1e2f4a5398d4000070012c8dc01e2f001398d40000f000038d401e2f000038d401e2f025398d43c75300129cb03c75302529cb03c7530000018000000000001800008b000001803c75300009cb03c7534a529cb0
noncomputable def c2750tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xf10252cbbd000f14a52cbbd000f14a597d31000000012cbbd000f10012cbbd0000400003aad000f100009d313c5f10000048d0000000003201001f10000048d000004b2ecb9d000f102597d31
noncomputable def c2750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 31326128348) c2750tll c2750tlr
noncomputable def c2750trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x1e3a0252c9de01e3a4a52c9de000040000058e01e3a000009a601e3a0012c9de3c5f1001294e53c5f1025294e501e3a4a539acd01e3a00139acd01e3a02539acd3c5f1000094e53c5f14a5294e5
noncomputable def c2750trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xf1027357eb000f14a7357eb0000702597647000074a597647000f1000757eb01e2f0012964701e2f025296470000f000096470000065d97383000000007579301e2f0000964701e2f4a529647
noncomputable def c2750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 39416707) c2750trl c2750trr
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33234456951501) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x4a53902539001394a597025974b2ec4a52c0252c0012c4a5290252900129000090000300000), (unpackWindows 7 4 5 0x1e3a000f101e2f0000f000070000400000), c2750t⟩
theorem c2750tll_closed : every (GhostNGram.checkLocal c2750M c2750S 3) c2750tll.values = true := by
  decide +kernel
theorem c2750tlr_closed : every (GhostNGram.checkLocal c2750M c2750S 3) c2750tlr.values = true := by
  decide +kernel
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 3) c2750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 31326128348) c2750tll c2750tlr (by decide +kernel) c2750tll_closed c2750tlr_closed
theorem c2750trl_closed : every (GhostNGram.checkLocal c2750M c2750S 3) c2750trl.values = true := by
  decide +kernel
theorem c2750trr_closed : every (GhostNGram.checkLocal c2750M c2750S 3) c2750trr.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 3) c2750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 39416707) c2750trl c2750trr (by decide +kernel) c2750trl_closed c2750trr_closed
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 3) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33234456951501) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 10979353457
noncomputable def c2751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4ffc0304ff000c0c3033c0cfc
noncomputable def c2751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333c03ef3f43fdfff433e
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2751t⟩
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  decide +kernel
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 12259353457
noncomputable def c2752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4ffc0307c3d33c0ff000c0c303cc0cfc
noncomputable def c2752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f30c3cccf00f833ef3f43fdfff4033
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2752t⟩
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tl.values = true := by
  decide +kernel
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tr.values = true := by
  decide +kernel
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 16099353457
noncomputable def c2753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03f403e0fcc0c100c0c3033f3c3d
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2753t⟩
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  decide +kernel
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 18659353457
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f4cfc00c0c30f0c00c1
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 21219353457
noncomputable def c2755tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f40fc10fff000c13c0f403fc0cff00ff0000c030300c3f00ffc
noncomputable def c2755tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff00fcc30ff0cffc003e00ff83ffd0cff4f3fd3fff40ffe
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2755t⟩
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tl.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tr.values = true := by
  decide +kernel
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 22499353457
noncomputable def c2756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff00f83fdfff43f303f40c1f0f4cfc00c0c303ff3cfd
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2756t⟩
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  decide +kernel
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 23779353457
noncomputable def c2757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03e0ff83f30307c3d00c0c3033f00fd
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2757t⟩
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  decide +kernel
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 25059353457
noncomputable def c2758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfffd00f8cff03f40c1f0f4cfc00c0c303ff3cfd
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2758t⟩
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  decide +kernel
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 2019353477
noncomputable def c2759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03070c103f70fc33f3c3000c0c3003f3cfc
noncomputable def c2759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fff30f3f3cf0fcf3f300f8c3ef0f8ff3
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2759t⟩
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tl.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tr.values = true := by
  decide +kernel
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 3299353477
noncomputable def c2760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03040fdc3f4cfc00c0c30f0c3cfc
noncomputable def c2760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff300fbc3e0fcfff3
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2760t⟩
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  decide +kernel
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 5859353477
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403e03f70fd33f7cfc0307c3000c0c3033f30c1
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 10979353477
noncomputable def c2762tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bd2000df112f480037c43be71bc6ea12f9c6f1ba8002b1bc6ea0ef98071ba84be601c6ea12f480001800000000060004480001806bd2000060000a8071ba8
noncomputable def c2762tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de38de335e978e378cd0008000e295e9780038a5035e000e294ef4de377c44bd378ddf112f48e377c4000e38ddf10ef48e377c4000f78ddf100000003201
noncomputable def c2762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1744844740) c2762tll c2762tlr
noncomputable def c2762trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7a5f78aa6980000e2aab601de38aa699e978e2a9a601df78aa699e97800048e035e00012380005e378d57a5f78de3340000e378d5000800012380005e2aa9e
noncomputable def c2762trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef4c6f153f4bd31bc54fd2f4807153f001a01c54fc003c6f153f00011bc4e0c00000716937a5e01c5378077c6f14de7a5f1bc5378ef4807153f
noncomputable def c2762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078501086) c2762trl c2762trr
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32176830669) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1b8e378de201c40018000), (unpackWindows 9 3 5 0x1af7a5e03bc006a5e93bd2001c0020000), c2762t⟩
theorem c2762tll_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tll.values = true := by
  decide +kernel
theorem c2762tlr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlr.values = true := by
  decide +kernel
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1744844740) c2762tll c2762tlr (by decide +kernel) c2762tll_closed c2762tlr_closed
theorem c2762trl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trl.values = true := by
  decide +kernel
theorem c2762trr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trr.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078501086) c2762trl c2762trr (by decide +kernel) c2762trl_closed c2762trr_closed
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32176830669) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 12259353477
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f430fc0f3f000c10fcc3f3f0000c03030fc0c3fff0
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c03f303c3c33cf3c0f8ff3e033f4fffd000f80c33
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 14819353477
noncomputable def c2764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0fbcfd00f83f303f7cfc0307c3000c0c3033f0cfd
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2764t⟩
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  decide +kernel
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 16099353477
noncomputable def c2765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0fcc03ef0f83ff33f40c103f7c3000c0c3033f3cfd
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2765t⟩
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  decide +kernel
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 18659353477
noncomputable def c2766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03f4cfdf3f4cfc00c0c30f0c00c1
noncomputable def c2766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2766t⟩
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tl.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tr.values = true := by
  decide +kernel
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 21219353477
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30400fd0fff0fffcffff0f0fcfc3f3f030000c030300c3f00ffc
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffff3fe00fcc33fffc0f833fefc3f4003e3c0f8f3fe
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 22499353477
noncomputable def c2768tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2afa8e2b7c43bea000df12afa80037c43bea38adf12af480001800000000060004480001806bd2000060000680037c4
noncomputable def c2768tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe2b9b50008000e2940d780038a57d5e000e2940000003201abeab8adf100038e2b7cc000eb8adf300002e2b99d
noncomputable def c2768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029364168644) c2768tll c2768tlr
noncomputable def c2768trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77c571aae7d5e00012380778071aae7d5e01c6ab8002000048e7d5e38ae354077ae2b8d57d5eb8ae3540d7800048e
noncomputable def c2768trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xabeb15c56fc003c5715bf3beb15c56fcefa80715bf000115cce0c0000071693001a01c56feafa80715bf
noncomputable def c2768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153864698542) c2768trl c2768trr
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32092895445) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22b880715c5638ac0018000), (unpackWindows 9 3 5 0x55f53beafabc0d780ef001a001c0020000), c2768t⟩
theorem c2768tll_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tll.values = true := by
  decide +kernel
theorem c2768tlr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tlr.values = true := by
  decide +kernel
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029364168644) c2768tll c2768tlr (by decide +kernel) c2768tll_closed c2768tlr_closed
theorem c2768trl_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768trl.values = true := by
  decide +kernel
theorem c2768trr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768trr.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153864698542) c2768trl c2768trr (by decide +kernel) c2768trl_closed c2768trr_closed
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32092895445) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 25059353477
noncomputable def c2769tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf7cae6bbcccdf2b9aef3337c80037c43df238aef3337c8e2bbcccbd2000060000680037c40000000060004480001806bd20000600f7c80037c4
noncomputable def c2769tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6e01c72b80d7800048ebe5e000123807b8071cae035e000e296f9780038a5000eb9aef5000000032010008000e294002000048e
noncomputable def c2769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954383316) c2769tll c2769tlr
noncomputable def c2769trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3df201c56fc0002e6ba9f000038aeadc00680715bf000115d4e0c0004d75383be6f15cf2b807bcd73caebe6f35cf2b80000071693
noncomputable def c2769trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6eb9ae79c07b8e2b9e7be6e38ae79c07bae6b9e7000f35cd77cf7ccd735df000f15cd77cf7cc5735dfcdf315cd77f37ccd735df
noncomputable def c2769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113992127) c2769trl c2769trr
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33224604846) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x135ce2b980715cd638ac0018000), (unpackWindows 10 3 5 0x337c9ef9be6e03def9781af001a001c0020000), c2769t⟩
theorem c2769tll_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tll.values = true := by
  decide +kernel
theorem c2769tlr_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tlr.values = true := by
  decide +kernel
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954383316) c2769tll c2769tlr (by decide +kernel) c2769tll_closed c2769tlr_closed
theorem c2769trl_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769trl.values = true := by
  decide +kernel
theorem c2769trr_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769trr.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113992127) c2769trl c2769trr (by decide +kernel) c2769trl_closed c2769trr_closed
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33224604846) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 23779353497
noncomputable def c2770tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f030fc3c3f0f03c000c03030fc0c3f03c
noncomputable def c2770tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fbf0fd000f800fd3cff3f3fc00304f0fd
noncomputable def c2770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c2770tll c2770tlr
noncomputable def c2770trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff83ffe3fffbf3fefc3f833fe3cff80ffe
noncomputable def c2770trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcf0ff00fccf03ffc0fff0ff
noncomputable def c2770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c2770trl c2770trr
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2770t⟩
theorem c2770tll_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tll.values = true := by
  decide +kernel
theorem c2770tlr_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tlr.values = true := by
  decide +kernel
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c2770tll c2770tlr (by decide +kernel) c2770tll_closed c2770tlr_closed
theorem c2770trl_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770trl.values = true := by
  decide +kernel
theorem c2770trr_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770trr.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c2770trl c2770trr (by decide +kernel) c2770trl_closed c2770trr_closed
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 2083353277
noncomputable def c2771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f403e0fcc0c100c0c3003300fd
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2771t⟩
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  decide +kernel
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 2083353297
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c03e0fcc00f03040fd00c0c300330cfd
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 2083353397
noncomputable def c2773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd00fb0fdf3040fd33f40c1c3040cc00c0c30c330cc1
noncomputable def c2773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfffcc3cfcf3c3f3cfccf330ccf333fcccff3
noncomputable def c2773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2773tl c2773tr
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2773t⟩
theorem c2773tl_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tl.values = true := by
  decide +kernel
theorem c2773tr_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tr.values = true := by
  decide +kernel
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2773tl c2773tr (by decide +kernel) c2773tl_closed c2773tr_closed
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 2083353477
noncomputable def c2774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3ccfd00f8c3e03f00c100c0c30f0c00fd
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2774t⟩
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  decide +kernel
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 2083353497
noncomputable def c2775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c133040fd03f30fc00c303030c00c1
noncomputable def c2775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f0f3f3cf0fcf3f3f3f403ec0f8ff3
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2775t⟩
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tl.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tr.values = true := by
  decide +kernel
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 5923513217
noncomputable def c2776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0fd33f7cfd03070c100c0c3030040fd
noncomputable def c2776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00f00cc3f3cfcc0cf
noncomputable def c2776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2776tl c2776tr
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2776t⟩
theorem c2776tl_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tl.values = true := by
  decide +kernel
theorem c2776tr_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tr.values = true := by
  decide +kernel
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2776tl c2776tr (by decide +kernel) c2776tl_closed c2776tr_closed
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 5923673217
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd00080fdc3f4cfd30040c100c0c3000070c1
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cfcfccff300f80330fcc00f
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 5923833217
noncomputable def c2778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b0fd33f7cfd03070c100c0c3030040fd
noncomputable def c2778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00f00cc3f3cfcc0cf
noncomputable def c2778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2778tl c2778tr
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2778t⟩
theorem c2778tl_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778tl.values = true := by
  decide +kernel
theorem c2778tr_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778tr.values = true := by
  decide +kernel
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2778tl c2778tr (by decide +kernel) c2778tl_closed c2778tr_closed
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 5923993217
noncomputable def c2779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0fd33f7cfd03070c100c0c3030040fd
noncomputable def c2779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00f00cc3f3cfcc0cf
noncomputable def c2779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2779tl c2779tr
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2779t⟩
theorem c2779tl_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tl.values = true := by
  decide +kernel
theorem c2779tr_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tr.values = true := by
  decide +kernel
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2779tl c2779tr (by decide +kernel) c2779tl_closed c2779tr_closed
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 5924313217
noncomputable def c2780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3f300f8033003c0fd33f4c0100c0c300307002
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2780t⟩
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  decide +kernel
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 5924473217
noncomputable def c2781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3f300f8033003c0fd33f4c0100c0c300307002
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2781t⟩
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  decide +kernel
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 5924633217
noncomputable def c2782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0fcc03e00cc00fc0080fd33f4c0100c0c300304c02
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2782t⟩
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  decide +kernel
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 5924793217
noncomputable def c2783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033fc3300ccc330fcf00203f4cfdf00403030c0c01030403e
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2783t⟩
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  decide +kernel
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 5925113217
noncomputable def c2784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03070c100c0c3030040fd
noncomputable def c2784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00f00cc3f3cfcc0cf
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2784t⟩
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tl.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tr.values = true := by
  decide +kernel
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 5925273217
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03070c100c0c3030040fd
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00f00cc3f3cfcc0cf
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2785t⟩
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tl.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tr.values = true := by
  decide +kernel
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 5925433217
noncomputable def c2786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3233f7cfdc0cb0c103f4c0100c0c3003070fd
noncomputable def c2786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2786t⟩
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tl.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tr.values = true := by
  decide +kernel
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 5925593217
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c803ec3f4cfdf3f40c1c304c0100c0c30f0040fd
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f330cc3f33fcc0cf
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 5925913217
noncomputable def c2788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c033c0c803e0fcc3fd03f4cfd300403030c0cf00304ffd
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2788t⟩
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  decide +kernel
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 5926073217
noncomputable def c2789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0c80fdc3f4cfd03070c100c0c303004cc1
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cfcfccff3c0f80330fcc00f
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2789t⟩
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tl.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 5926393217
noncomputable def c2790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c803ec3f4cfdf3f70c1f0f4c0100c0c3003040fd
noncomputable def c2790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3c00fc03f3f333cc3f33fcc0cf
noncomputable def c2790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2790tl c2790tr
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2790t⟩
theorem c2790tl_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tl.values = true := by
  decide +kernel
theorem c2790tr_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tr.values = true := by
  decide +kernel
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2790tl c2790tr (by decide +kernel) c2790tl_closed c2790tr_closed
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 8483353217
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0cf83f33ff4cfd0ff403e0304cf03fc033000c0c303cc00fd
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 9763673217
noncomputable def c2792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d03f40c100c0c300c0403d
noncomputable def c2792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c03e3ff40c20f080f3
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2792t⟩
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tl.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tr.values = true := by
  decide +kernel
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 9763993217
noncomputable def c2793tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0100c07030130c070001000c03030000043001
noncomputable def c2793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f700fd0c3f700c133c043f010030400fd
noncomputable def c2793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200449) c2793tll c2793tlr
noncomputable def c2793trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003330f08003e000cc03c23000800c2c030b03c2
noncomputable def c2793trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3c03cfc0f3c00cfc0fccc3f30003f00cf
noncomputable def c2793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2793trl c2793trr
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2793t⟩
theorem c2793tll_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793tll.values = true := by
  decide +kernel
theorem c2793tlr_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793tlr.values = true := by
  decide +kernel
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200449) c2793tll c2793tlr (by decide +kernel) c2793tll_closed c2793tlr_closed
theorem c2793trl_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793trl.values = true := by
  decide +kernel
theorem c2793trr_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793trr.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2793trl c2793trr (by decide +kernel) c2793trl_closed c2793trr_closed
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 9764313217
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc03010304f3000c0c300cc0cf0
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33e0fcc3c20ff4ffd030803e
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 9765273217
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00f80f20fc83f333f4c3d03f430100c0c300304ffd
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 9765593217
noncomputable def c2796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f433d00f4c3d3cf4ff00c04f3000c0c3033c00c1
noncomputable def c2796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf303cf0f333c33e03cc3f23ff40f200f83f3
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2796t⟩
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tl.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tr.values = true := by
  decide +kernel
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 11043993217
noncomputable def c2797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0f30c0803e0fcc0fd33f40c100c0c3030f4ffd
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2797t⟩
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  decide +kernel
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 11044313217
noncomputable def c2798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0cf83f30c083fd3ff403e03f4ff00304f3000c0c3033c0cfd
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2798t⟩
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  decide +kernel
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 11045593217
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd3fc00c100c0c3033c3c3d
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cff3333c3cf0cf8cf3fff433200f83f3
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 11046073217
noncomputable def c2800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0cf83f30cc83fd3ff403e03f4ff00304f3000c0c3033c0cfd
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2800t⟩
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  decide +kernel
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 12323353337
noncomputable def c2801t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f300f3cc0fe0c3f4003e03ccc00c10cf04c00c000c03030cc03000fd
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2801t⟩
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801t.values = true := by
  decide +kernel
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 12323353437
noncomputable def c2802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f4f3c1fcf0400fdcc0f000c1000c030303c0c033c1
noncomputable def c2802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cff0f3fff3300fcc03cf0fccf3f33303fbc0fe03cccff33
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2802t⟩
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 2) c2802tl.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 2) c2802tr.values = true := by
  decide +kernel
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 2) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 12323353537
noncomputable def c2803tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf043fc1cfff333fc33ff000c1cc3f3303c303f033f0000c030300ffc0c3fc
noncomputable def c2803tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c03f333ff80f3303fcc003e303f80ffd0c3f433fd0fff4c3fe
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2803t⟩
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tl.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803tr.values = true := by
  decide +kernel
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 2) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 12323353577
noncomputable def c2804t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc03cf000f8c0fe03ccc33c1003f7303c000c030300030430fd
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2804t⟩
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804t.values = true := by
  decide +kernel
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 14883353277
noncomputable def c2805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf3300c100c0c3033330c1
noncomputable def c2805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcff3c0f83f3cfcfff3
noncomputable def c2805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2805tl c2805tr
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2805t⟩
theorem c2805tl_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tl.values = true := by
  decide +kernel
theorem c2805tr_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tr.values = true := by
  decide +kernel
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2805tl c2805tr (by decide +kernel) c2805tl_closed c2805tr_closed
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 14883353297
noncomputable def c2806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf3300c100c0c3033330c1
noncomputable def c2806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffff30fcf3f33fcf03f
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2806t⟩
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tl.values = true := by
  decide +kernel
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tr.values = true := by
  decide +kernel
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 14883353477
noncomputable def c2807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0fbcfd00f83f303f7cfc0307c3000c0c3033f0cfd
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2807t⟩
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  decide +kernel
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 14883353497
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff0fcfcfd00fbc3f03f7cfc0307c3000c0c3033f0cfd
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 18723513217
noncomputable def c2809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300200fb0fd33f7cfd03070c100c0c30f0040fd
noncomputable def c2809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2809t⟩
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tl.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tr.values = true := by
  decide +kernel
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 18723673217
noncomputable def c2810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb002c3f4cfdf3f40c1c30400100c0c30f0040fd
noncomputable def c2810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2810t⟩
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tl.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tr.values = true := by
  decide +kernel
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 18723833217
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00803e33f7cfd000b0c103f7c0100c0c3003070fd
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 18723993217
noncomputable def c2812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00803ec3f4cfdf3f40c1c304c0100c0c30f0040fd
noncomputable def c2812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2812t⟩
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tl.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tr.values = true := by
  decide +kernel
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 18724313217
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f4cfdf3f7c0100c0c30f0c00c1
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 18724473217
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fc3ff0fcc03ef0cfc3f33f40c103f4c0100c0c30f007002
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 18724633217
noncomputable def c2815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008cfdf3f7002f0040c100c0c30f0c00fd
noncomputable def c2815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f30fbc3ef0cccff
noncomputable def c2815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2815tl c2815tr
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2815t⟩
theorem c2815tl_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815tl.values = true := by
  decide +kernel
theorem c2815tr_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815tr.values = true := by
  decide +kernel
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2815tl c2815tr (by decide +kernel) c2815tl_closed c2815tr_closed
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 18724793217
noncomputable def c2816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fc3ff0fccc33f0cfc3fc0080fd33f7c0100c0c30030403e
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2816t⟩
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  decide +kernel
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 18725113217
noncomputable def c2817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303200fb0fd33f7cfd03070c100c0c30f0040fd
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2817t⟩
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tl.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 18725273217
noncomputable def c2818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c803ec3f4cfdf3f40c1c304c0100c0c30f0040fd
noncomputable def c2818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c2818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2818tl c2818tr
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2818t⟩
theorem c2818tl_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818tl.values = true := by
  decide +kernel
theorem c2818tr_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818tr.values = true := by
  decide +kernel
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2818tl c2818tr (by decide +kernel) c2818tl_closed c2818tr_closed
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 18725433217
noncomputable def c2819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3233f7cfdc0cb0c103f7c0100c0c3003070fd
noncomputable def c2819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c2819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2819tl c2819tr
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2819t⟩
theorem c2819tl_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tl.values = true := by
  decide +kernel
theorem c2819tr_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tr.values = true := by
  decide +kernel
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2819tl c2819tr (by decide +kernel) c2819tl_closed c2819tr_closed
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 18725593217
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3333f7cfdc0cb0c103f7c0100c0c3003070fd
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 18725913217
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fdf3c3c0100c0c3033c00c1
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3fc0c803ef0cccff
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 18726073217
noncomputable def c2822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303200f8cfd03f70fdf3f70c13307c0100c0c300307cc1
noncomputable def c2822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2822t⟩
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tl.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tr.values = true := by
  decide +kernel
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 18726393217
noncomputable def c2823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80fd33f40c100c0c30f007c3d
noncomputable def c2823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfff3fc3f3f0cccf3f3cfc3f
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2823t⟩
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tl.values = true := by
  decide +kernel
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tr.values = true := by
  decide +kernel
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 21283353257
noncomputable def c2824tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10cf300fcc0ff3030cc000c0303003fc003cc
noncomputable def c2824tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff4f0fd00ff4c0fd300f4f03d003f430fd
noncomputable def c2824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c2824tll c2824tlr
noncomputable def c2824trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3000f803fe03ff83ffd3cff40ffd33ff4fffd
noncomputable def c2824trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffc30ff0cfcc0ff30ffcc03ff
noncomputable def c2824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2824trl c2824trr
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2824t⟩
theorem c2824tll_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tll.values = true := by
  decide +kernel
theorem c2824tlr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tlr.values = true := by
  decide +kernel
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c2824tll c2824tlr (by decide +kernel) c2824tll_closed c2824tlr_closed
theorem c2824trl_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824trl.values = true := by
  decide +kernel
theorem c2824trr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824trr.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2824trl c2824trr (by decide +kernel) c2824trl_closed c2824trr_closed
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 21283353297
noncomputable def c2825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f403fd03f043fcc0030400fd0c3300ff00ffc030f0000c030300cfc033cc
noncomputable def c2825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff300fcc0ff30ffc0ffe00fcc003e03ff43ffd00ff80ff3
noncomputable def c2825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2825tl c2825tr
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2825t⟩
theorem c2825tl_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825tl.values = true := by
  decide +kernel
theorem c2825tr_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825tr.values = true := by
  decide +kernel
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2825tl c2825tr (by decide +kernel) c2825tl_closed c2825tr_closed
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 21283353457
noncomputable def c2826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f40fc10fff000c13c0f403fc0cff00ff0000c030300c3f00ffc
noncomputable def c2826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff00fcc30ff0cffc003e00ff83ffd0cff4f3fd3fff40ffe
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2826t⟩
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tl.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tr.values = true := by
  decide +kernel
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 21283353497
noncomputable def c2827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd0fff000c103f0430fc000c0303003fc033fc
noncomputable def c2827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff3c3fc03ff3cffc03f3000f803fe03ff8f03f
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2827t⟩
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tl.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tr.values = true := by
  decide +kernel
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 22563353257
noncomputable def c2828tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f400c103f0433cc000c030300c3303fcc
noncomputable def c2828tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff4c3fd0cff4f0fd003f4c0fd0c3f403fd
noncomputable def c2828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2828tll c2828tlr
noncomputable def c2828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc33ff03ffc30ff03fcc3ff300ffc03f303ff830f3000f8cffd0fff4fffd00ff833f3
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2828t⟩
theorem c2828tll_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tll.values = true := by
  decide +kernel
theorem c2828tlr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tlr.values = true := by
  decide +kernel
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2828tll c2828tlr (by decide +kernel) c2828tll_closed c2828tlr_closed
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tr.values = true := by
  decide +kernel
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 22563353277
noncomputable def c2829tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x37cc8040004df3201012b37cd8f2acacdf363c0000000c806aca800363c012a37cd8f2ac38000180000000006000438000180012a000d8f2aca8df363c
noncomputable def c2829tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1737cdf140020df38d5001637cdf14954cdf37c5655337cdf1400580037c5255237cdf1495480037c52558000e275956000389d6552000df159548df37c5
noncomputable def c2829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536885405) c2829tll c2829tlr
noncomputable def c2829trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8f9beb389563e6face000801beb38956006face655801beb38002000038e25580000e389564df38d5655837ce3540024df38d5655937ce355956000038e
noncomputable def c2829trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12af9c52ceacabe714b30000f9be6bc04a80714b3ab2a01c52cc04abe6f9a7ab2af9be69c04a806f9a7000001c564c0003e71593ab2a01be69c000006f9af
noncomputable def c2829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741137836750) c2829trl c2829trr
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 641575368917) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f98df37cde01bc0018000), (unpackWindows 6 3 5 0x2aca809565584ab00020000), c2829t⟩
theorem c2829tll_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829tll.values = true := by
  decide +kernel
theorem c2829tlr_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829tlr.values = true := by
  decide +kernel
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536885405) c2829tll c2829tlr (by decide +kernel) c2829tll_closed c2829tlr_closed
theorem c2829trl_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829trl.values = true := by
  decide +kernel
theorem c2829trr_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829trr.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741137836750) c2829trl c2829trr (by decide +kernel) c2829trl_closed c2829trr_closed
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 641575368917) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 22563353297
noncomputable def c2830tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eab80095390008000e67404b8009539000038d4806eabd6357440000000c8040005635201baae38d5d12eab8003744012e38d5d12eab8000180000000006000438000180012e000dd1004bd635744
noncomputable def c2830tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20e359dd25d4000e77557500039dd25db58d63355768e358cd001b58d6335576d6358cd001a38d633497680038cd55da000e336eabd639539baae38e54e404bd639539001a000e3349768e358cd
noncomputable def c2830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20281791801) c2830tll c2830tlr
noncomputable def c2830trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1577000048f55d51ac6f98977000048f55d401c6f9800246b1bd625d401c6f9897546b1be655d40002e98002000038e25d40002e9897556359dd55d438d677400256359dd55d558d67740020071bd6
noncomputable def c2830trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x157746b1cd755dc01c735c97746b1cd7baaf1ac6adc00046b1ab7012f1ac6adc9770071cd7012e01c6adeeabc6b36ab000001c6adeeab80736ab00011acda4c04b80736ab012f1acdaaeeab8071ab7
noncomputable def c2830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 472723) c2830trl c2830trr
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 649897138653) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a8e358d6201c40018000), (unpackWindows 6 3 5 0x2eab809755d44ba80020000), c2830t⟩
theorem c2830tll_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830tll.values = true := by
  decide +kernel
theorem c2830tlr_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830tlr.values = true := by
  decide +kernel
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20281791801) c2830tll c2830tlr (by decide +kernel) c2830tll_closed c2830tlr_closed
theorem c2830trl_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830trl.values = true := by
  decide +kernel
theorem c2830trr_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830trr.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 472723) c2830trl c2830trr (by decide +kernel) c2830trl_closed c2830trr_closed
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 649897138653) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 22563353457
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0cff430fd3c0f400fd3c3f43ffc0030430fc000c030300cff00fc1
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff03fcc30ff0cffc03fe03ff8fffd03ff43ffd000f803f3
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 2) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 2) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 2) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 22563353477
noncomputable def c2832tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc806ada80036c4ab6a38a5b12adaa6296c4012a000daf004a8e296bc000000006000438000180ab4e000060004aa6296bc
noncomputable def c2832tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9568e298d5001638a5f14005a6297c5000838a6355b56800389d000097cc804002000389d255a000e27400580037c5
noncomputable def c2832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14627329) c2832tll c2832tlr
noncomputable def c2832trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d5b14c6a989568071aa66d5a01c6a98956c531aa600080000e38956800038e000898a6354956a6298d56d5a98a6355b56800038e
noncomputable def c2832trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2adac5314b7012a01c52deada80714b7012b14c52dc000006f9af000914beb380000071593000114c564c000452f9af
noncomputable def c2832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537328334) c2832trl c2832trr
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878660389077) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8a6201c6297806f4c5238a40018000), (unpackWindows 6 3 5 0x2ada80956d5a4ab40020000), c2832t⟩
theorem c2832tll_closed : every (GhostNGram.checkLocal c2832M c2832S 2) c2832tll.values = true := by
  decide +kernel
theorem c2832tlr_closed : every (GhostNGram.checkLocal c2832M c2832S 2) c2832tlr.values = true := by
  decide +kernel
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 2) c2832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14627329) c2832tll c2832tlr (by decide +kernel) c2832tll_closed c2832tlr_closed
theorem c2832trl_closed : every (GhostNGram.checkLocal c2832M c2832S 2) c2832trl.values = true := by
  decide +kernel
theorem c2832trr_closed : every (GhostNGram.checkLocal c2832M c2832S 2) c2832trr.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 2) c2832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537328334) c2832trl c2832trr (by decide +kernel) c2832trl_closed c2832trr_closed
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 2) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878660389077) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 22563353497
noncomputable def c2833t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fc03ff000f803fe00fcc0fc1003f430fc000c030300030430fd
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2833t⟩
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833t.values = true := by
  decide +kernel
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 23844313217
noncomputable def c2834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33e0fcc3c20ff4ffd00f80fd3fc00c13cc003030c033033c0cfd
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2834t⟩
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  decide +kernel
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 867353237
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc304cc1f307c0c00c303030c00c1
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfe00fb03e33f83f3
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 867513257
noncomputable def c2836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfe00f8cfe0fcf0fdc3040fdc00403030c3c0c0304002
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2836t⟩
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  decide +kernel
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 867673257
noncomputable def c2837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c30400100c0c30f033001
noncomputable def c2837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfe000803e33f83f3
noncomputable def c2837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2837tl c2837tr
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2837t⟩
theorem c2837tl_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tl.values = true := by
  decide +kernel
theorem c2837tr_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tr.values = true := by
  decide +kernel
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2837tl c2837tr (by decide +kernel) c2837tl_closed c2837tr_closed
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 867833257
noncomputable def c2838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfe00f8cfe0fcf0fdc3040fdc00403030c3c0c0304002
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2838t⟩
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  decide +kernel
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 867993257
noncomputable def c2839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040fdc3f700100c0c30f0300c1
noncomputable def c2839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc03300f8cfef3fb033
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2839t⟩
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tl.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tr.values = true := by
  decide +kernel
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 868313257
noncomputable def c2840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70c13307cc1f03300100c303030c00c1
noncomputable def c2840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccfe000803ec0fbcfe
noncomputable def c2840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2840tl c2840tr
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2840t⟩
theorem c2840tl_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tl.values = true := by
  decide +kernel
theorem c2840tr_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tr.values = true := by
  decide +kernel
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2840tl c2840tr (by decide +kernel) c2840tl_closed c2840tr_closed
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 868473257
noncomputable def c2841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c30400100c0c30f033001
noncomputable def c2841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfe000803e33f83f3
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2841t⟩
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tl.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tr.values = true := by
  decide +kernel
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 869113257
noncomputable def c2842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfe00f8cfe0fcf0fdc3040fdc00403030c3c0c0304032
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2842t⟩
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  decide +kernel
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 869273257
noncomputable def c2843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f700100c0c30f030c01
noncomputable def c2843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfec0c803e33f83f3
noncomputable def c2843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2843tl c2843tr
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2843t⟩
theorem c2843tl_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tl.values = true := by
  decide +kernel
theorem c2843tr_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tr.values = true := by
  decide +kernel
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2843tl c2843tr (by decide +kernel) c2843tl_closed c2843tr_closed
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 869433257
noncomputable def c2844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040fdc3f700100c0c30f0300c1
noncomputable def c2844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfef0c803e33f83f3
noncomputable def c2844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2844tl c2844tr
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2844t⟩
theorem c2844tl_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tl.values = true := by
  decide +kernel
theorem c2844tr_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tr.values = true := by
  decide +kernel
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2844tl c2844tr (by decide +kernel) c2844tl_closed c2844tr_closed
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 869593257
noncomputable def c2845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040fdc3f700100c0c30f0300c1
noncomputable def c2845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccc3300f8cfef3fbc33
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2845t⟩
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tl.values = true := by
  decide +kernel
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tr.values = true := by
  decide +kernel
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 869913257
noncomputable def c2846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f04c0cf0300f000c0c30c3c3001
noncomputable def c2846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3f83f3cfcc0fec3f803203f70fd00f8cfe
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2846t⟩
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tl.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tr.values = true := by
  decide +kernel
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 870073257
noncomputable def c2847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfe00f8cfe0fcf0fdc3040fdc00403030c3c0c0304032
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2847t⟩
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  decide +kernel
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 870233257
noncomputable def c2848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fdc00cbc0010030400fdfc030f3cc000c030303c033f3cc
noncomputable def c2848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfccfffeffff803f30c3fbf0fe3cfcbf3f2000f83ffe
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2848t⟩
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tl.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tr.values = true := by
  decide +kernel
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 867513277
noncomputable def c2849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3f803e33f83f3c3f70c103f7c0c00c0c300307002
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2849t⟩
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  decide +kernel
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 867673277
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f400100c0c30f0300c1
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfec00803e33f83f3
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 867833277
noncomputable def c2851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfe00f8cfe0fcc00203f70fd030403030c3c0cc307002
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2851t⟩
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  decide +kernel
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 867993277
noncomputable def c2852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203f70fdc0080c100c0c30f0330c1
noncomputable def c2852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03333fbcfe00cc3f3
noncomputable def c2852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2852tl c2852tr
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2852t⟩
theorem c2852tl_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tl.values = true := by
  decide +kernel
theorem c2852tr_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tr.values = true := by
  decide +kernel
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2852tl c2852tr (by decide +kernel) c2852tl_closed c2852tr_closed
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 868473277
noncomputable def c2853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0fcc0fdc00803e3007c0100c0c30f0300c1
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2853t⟩
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  decide +kernel
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 869113277
noncomputable def c2854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3f803e33f83f3c3f70c103f7c0c00c0c300307032
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2854t⟩
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  decide +kernel
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 869273277
noncomputable def c2855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfe00f8cfe0fcf0fdc3040fd300403030c3c0c0307032
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2855t⟩
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  decide +kernel
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 869433277
noncomputable def c2856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80fdc3f40c100c0c30f0330c1
noncomputable def c2856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfef0c803e33f83f3
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2856t⟩
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tl.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tr.values = true := by
  decide +kernel
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 869593277
noncomputable def c2857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203f70fdc0c80c100c0c30f0330c1
noncomputable def c2857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc3333fbcfe30cc3f3
noncomputable def c2857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2857tl c2857tr
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2857t⟩
theorem c2857tl_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tl.values = true := by
  decide +kernel
theorem c2857tr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tr.values = true := by
  decide +kernel
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2857tl c2857tr (by decide +kernel) c2857tl_closed c2857tr_closed
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 870073277
noncomputable def c2858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3307cc103f40c100c0c30f0330c1
noncomputable def c2858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfe00fb03e33f83f3
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2858t⟩
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tl.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tr.values = true := by
  decide +kernel
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 870233277
noncomputable def c2859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203f70fdc0cbccc0307c0c00c0c3033330c1
noncomputable def c2859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfffe0fcf3f30ffb3fec0f8cfef3f8ffe
noncomputable def c2859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2859tl c2859tr
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2859t⟩
theorem c2859tl_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859tl.values = true := by
  decide +kernel
theorem c2859tr_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859tr.values = true := by
  decide +kernel
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2859tl c2859tr (by decide +kernel) c2859tl_closed c2859tr_closed
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c2860M : Machine 4 := unpackMachine4 867513297
noncomputable def c2860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdf0300c100c303030c30c1
noncomputable def c2860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfe00fb03e33fb033
noncomputable def c2860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2860tl c2860tr
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2860t⟩
theorem c2860tl_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tl.values = true := by
  decide +kernel
theorem c2860tr_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tr.values = true := by
  decide +kernel
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2860tl c2860tr (by decide +kernel) c2860tl_closed c2860tr_closed
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 867673297
noncomputable def c2861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f400100c0c30f033001
noncomputable def c2861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfe300803e33fb033
noncomputable def c2861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2861tl c2861tr
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2861t⟩
theorem c2861tl_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tl.values = true := by
  decide +kernel
theorem c2861tr_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tr.values = true := by
  decide +kernel
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2861tl c2861tr (by decide +kernel) c2861tl_closed c2861tr_closed
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 867833297
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c30f0330c1
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03300f8cfef3f83f3
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 867993297
noncomputable def c2863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03333fbcfe0fccc0203f70fd030403030c3c0cc30403e
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2863t⟩
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  decide +kernel
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 868313297
noncomputable def c2864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f700c00c0c300033c0c
noncomputable def c2864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc03300f8cfef3fb033
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2864t⟩
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tl.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tr.values = true := by
  decide +kernel
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 868633297
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080fdc3f40c100c0c30f0330c1
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033c0f8cfef3f83f3
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 869273297
noncomputable def c2866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4c0100c0c30f033c01
noncomputable def c2866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfe30c803e33fb033
noncomputable def c2866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2866tl c2866tr
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2866t⟩
theorem c2866tl_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tl.values = true := by
  decide +kernel
theorem c2866tr_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tr.values = true := by
  decide +kernel
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2866tl c2866tr (by decide +kernel) c2866tl_closed c2866tr_closed
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 869433297
noncomputable def c2867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80fdc3f40c100c0c30f0330c1
noncomputable def c2867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03300f8cfef3f83f3
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2867t⟩
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tl.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tr.values = true := by
  decide +kernel
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 869593297
noncomputable def c2868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203f70fd30c80c100c0c30f0330c1
noncomputable def c2868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc3333fbcfec0cc3f3
noncomputable def c2868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2868tl c2868tr
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2868t⟩
theorem c2868tl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tl.values = true := by
  decide +kernel
theorem c2868tr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tr.values = true := by
  decide +kernel
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2868tl c2868tr (by decide +kernel) c2868tl_closed c2868tr_closed
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 870073297
noncomputable def c2869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03333fbcfe0fccc3203f70fd030403030c3c0cc30403e
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2869t⟩
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  decide +kernel
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 870233297
noncomputable def c2870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3040fdc3f7c0c00c0c3030300c1
noncomputable def c2870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfe03fb0fe33fb033
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2870t⟩
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tl.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tr.values = true := by
  decide +kernel
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 867353337
noncomputable def c2871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0fd00f8cfe3033c0c00c0c3000300c1
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2871t⟩
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  decide +kernel
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 8547353357
noncomputable def c2872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33ccc3cc0cf000c0c300cc0ff0
noncomputable def c2872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccfe3ff83f30ff403e30f4f3d03f433e
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2872t⟩
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tl.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tr.values = true := by
  decide +kernel
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 21347353357
noncomputable def c2873tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3cf00fc0ff03cc3f3000c0c30f0c0cf0
noncomputable def c2873tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f33fcc0304cccf030f0cfc33ccc
noncomputable def c2873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2873tll c2873tlr
noncomputable def c2873trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0ff4ffd00f80fd30f433d3cf4cfd
noncomputable def c2873trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc3fe3cf80fe33f8ffe
noncomputable def c2873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2873trl c2873trr
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2873t⟩
theorem c2873tll_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tll.values = true := by
  decide +kernel
theorem c2873tlr_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tlr.values = true := by
  decide +kernel
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2873tll c2873tlr (by decide +kernel) c2873tll_closed c2873tlr_closed
theorem c2873trl_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873trl.values = true := by
  decide +kernel
theorem c2873trr_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873trr.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2873trl c2873trr (by decide +kernel) c2873trl_closed c2873trr_closed
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 8547353377
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cf333ff0f3c0ff0f030f30fcc3c3000c0c300cc0cf0
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3ccfe0cf8f3e3ff8ffd00f8cfd03040fd0ff4c3e
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 21347353377
noncomputable def c2875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc13f33fcc3330c0cf033ccc3fc3cf00fc3c3000c0c3033c3ff0
noncomputable def c2875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff0ff80fe33f8ffe0cf803e30f83fd03f4cfd3ff4f3e
noncomputable def c2875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2875tl c2875tr
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2875t⟩
theorem c2875tl_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tl.values = true := by
  decide +kernel
theorem c2875tr_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tr.values = true := by
  decide +kernel
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2875tl c2875tr (by decide +kernel) c2875tl_closed c2875tr_closed
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 2147353397
noncomputable def c2876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdf0300c100c303030c30c1
noncomputable def c2876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcfff3303c3f3c0f8cfef3fb3f3
noncomputable def c2876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2876tl c2876tr
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2876t⟩
theorem c2876tl_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tl.values = true := by
  decide +kernel
theorem c2876tr_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tr.values = true := by
  decide +kernel
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2876tl c2876tr (by decide +kernel) c2876tl_closed c2876tr_closed
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 11107353397
noncomputable def c2877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f8cfe0fcc0c100c0c30f0300fd
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2877t⟩
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  decide +kernel
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 11107353437
noncomputable def c2878tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d52000ead2e9a800048c04ee000123004580001800000000060135480001809dd20000602a9a800048c
noncomputable def c2878tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3dd236feb90f77e7f9fc04d5236feb90f77b7f9fc04d5e01b7f00f77806dfc04d5edfe7f01357e7f9fc0
noncomputable def c2878tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062064896692) c2878tlll c2878tllr
noncomputable def c2878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xba6a000da940000003201aa6a000da96e9ae7f94fc01eedfe53f2a9ae7f94fc01ef9fe53f2a9ab7f94fcba6a01b53f007b806d4fc003b9fe7fa0f74ff3fae4003a01b7fa000eb7f9fe8aa6a01b53f2e9ab7f94fc
noncomputable def c2878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328486284004) c2878tll c2878tlr
noncomputable def c2878trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xba6bfcc1e9807b8db07a6aa6bfcc1e9aa9a8db07a6000800016380007f3ae9eba6a36c1e980000dbfcf5ba6bfcff2f407bff3fcbd01ee36ff2f40020003cadaa6a36ff2f6e9a8dbfcbdaa6bfcff2f40007f3fcf5
noncomputable def c2878trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf9fe757c009806dd5f000edfe757d354e7f98574d52dfe615cf74b7f98573dd39fe615d354806d85700019fe4e0c0000079993000ffcfef980000dbaece0026000ef980038dbfbe60000dfe4e0cf74806d857
noncomputable def c2878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33285146534) c2878trl c2878trr
noncomputable def c2878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84691400357) c2878tl c2878tr
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1fcfc6dfe7f96ff201b40018000), (unpackWindows 10 3 5 0x13b80f7ba6b54d40099ee94d52001c0020000), c2878t⟩
theorem c2878tlll_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tlll.values = true := by
  decide +kernel
theorem c2878tllr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tllr.values = true := by
  decide +kernel
theorem c2878tll_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062064896692) c2878tlll c2878tllr (by decide +kernel) c2878tlll_closed c2878tllr_closed
theorem c2878tlr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tlr.values = true := by
  decide +kernel
theorem c2878tl_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328486284004) c2878tll c2878tlr (by decide +kernel) c2878tll_closed c2878tlr_closed
theorem c2878trl_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878trl.values = true := by
  decide +kernel
theorem c2878trr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878trr.values = true := by
  decide +kernel
theorem c2878tr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33285146534) c2878trl c2878trr (by decide +kernel) c2878trl_closed c2878trr_closed
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84691400357) c2878tl c2878tr (by decide +kernel) c2878tl_closed c2878tr_closed
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 23907353437
noncomputable def c2879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30400fd0cff0f3fcfcff3f03c3c3f3f030000c030303c0f3f0fc
noncomputable def c2879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffffffe00fcc33ff03ff83ffefc3f4003e0c3f8fffe
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2879t⟩
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879tl.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879tr.values = true := by
  decide +kernel
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 867513457
noncomputable def c2880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfe00f8cfe0fcf0fdc3040fdf00403030c3c3c0307002
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2880t⟩
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  decide +kernel
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 867673457
noncomputable def c2881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f400100c0c30f0f3c01
noncomputable def c2881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfec00803e33f83f3
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2881t⟩
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tl.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tr.values = true := by
  decide +kernel
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 867833457
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7c0100c0c30f0f00c1
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfec00803e33f83f3
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 867993457
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3040fdc3f7c0100c0c30f0f00c1
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc03300f8cfef3fb033
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 868473457
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0fcc0fdc00803e3007c0100c0c30f0f00c1
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 869113457
noncomputable def c2885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfe00f8cfe0fcf0fdc3040fdf00403030c3c3c0307032
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2885t⟩
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  decide +kernel
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 869273457
noncomputable def c2886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304c0100c0c30f0f3c01
noncomputable def c2886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfec0c803e33f83f3
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2886t⟩
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  decide +kernel
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 869433457
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040fdc3f7c0100c0c30f0f00c1
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfef0c803e33f83f3
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 869593457
noncomputable def c2888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040fdc3f7c0100c0c30f0f00c1
noncomputable def c2888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccc3300f8cfef3fbc33
noncomputable def c2888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2888tl c2888tr
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2888t⟩
theorem c2888tl_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888tl.values = true := by
  decide +kernel
theorem c2888tr_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888tr.values = true := by
  decide +kernel
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2888tl c2888tr (by decide +kernel) c2888tl_closed c2888tr_closed
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 870073457
noncomputable def c2889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc304cc1f307c0100c0c30f0f00c1
noncomputable def c2889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccfec0c803ec0fbcfe
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2889t⟩
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tl.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tr.values = true := by
  decide +kernel
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 867513477
noncomputable def c2890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc304cc1f307c3c00c303030c00c1
noncomputable def c2890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccfef00803ec0fbcfe
noncomputable def c2890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2890tl c2890tr
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2890t⟩
theorem c2890tl_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tl.values = true := by
  decide +kernel
theorem c2890tr_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tr.values = true := by
  decide +kernel
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2890tl c2890tr (by decide +kernel) c2890tl_closed c2890tr_closed
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 867673477
noncomputable def c2891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f400100c0c30f0f3001
noncomputable def c2891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfef00803e33f83f3
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2891t⟩
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tl.values = true := by
  decide +kernel
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tr.values = true := by
  decide +kernel
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 867833477
noncomputable def c2892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c30f0f30c1
noncomputable def c2892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfef00803e33f83f3
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2892t⟩
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tl.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tr.values = true := by
  decide +kernel
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 867993477
noncomputable def c2893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080fdc3f40c100c0c30f0f30c1
noncomputable def c2893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03300f8cfef3f83f3
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2893t⟩
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tl.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tr.values = true := by
  decide +kernel
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 868313477
noncomputable def c2894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc0200f8cfef0f00c100c0c3030f00fd
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2894t⟩
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  decide +kernel
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 869273477
noncomputable def c2895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4c0100c0c30f0f3c01
noncomputable def c2895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfef0c803e33f83f3
noncomputable def c2895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2895tl c2895tr
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2895t⟩
theorem c2895tl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tl.values = true := by
  decide +kernel
theorem c2895tr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tr.values = true := by
  decide +kernel
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2895tl c2895tr (by decide +kernel) c2895tl_closed c2895tr_closed
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 869433477
noncomputable def c2896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0c803e33f80c100c0c30f0f00fd
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2896t⟩
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  decide +kernel
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 869593477
noncomputable def c2897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc03e33fbc3303040fd00c0c30f0f3c32
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2897t⟩
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  decide +kernel
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 870233477
noncomputable def c2898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc03e33fbcfe03040fd00c0c30f0f3c32
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2898t⟩
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  decide +kernel
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 867513497
noncomputable def c2899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdf0f00c100c303030c30c1
noncomputable def c2899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfe00fb03e33fbc33
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2899t⟩
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tl.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tr.values = true := by
  decide +kernel
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 867673497
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f400100c0c30f0f3001
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfef00803e33fbc33
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 867833497
noncomputable def c2901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c30f0f30c1
noncomputable def c2901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc3300f8cfef3f83f3
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2901t⟩
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  decide +kernel
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 867993497
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203f70fd30080c100c0c30f0f30c1
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc3333fbcfec0cc3f3
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 868313497
noncomputable def c2903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330fcfc0200f8cfef0f00c100c0c3030f00fd
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2903t⟩
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  decide +kernel
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 869273497
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4c0100c0c30f0f3c01
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfef0c803e33fbc33
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 869433497
noncomputable def c2905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc03e33fbc3303040fd00c0c30f0f3c32
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2905t⟩
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  decide +kernel
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 869593497
noncomputable def c2906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc03e33fbc3303040fd00c0c30f0f3c32
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2906t⟩
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  decide +kernel
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 870233497
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330fcc03e33fbcfe03040fd00c0c30f0f3c32
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 867353537
noncomputable def c2908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c0c300fc00fc
noncomputable def c2908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f83fe3ff803e03043c103f40fe
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2908t⟩
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tl.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tr.values = true := by
  decide +kernel
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 867353577
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03e33f80c100c0c30f0f00fd
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 11107353597
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307cfcfff0ff000c0c3033c3c3c
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333ccfe0ff403e0cf8ffe
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 3491513217
noncomputable def c2911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c0f40fdc3f40c100c0c30c0070c1
noncomputable def c2911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2911t⟩
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tl.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tr.values = true := by
  decide +kernel
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 3491673217
noncomputable def c2912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb03d03f70fdc0040c100c0c3000070c1
noncomputable def c2912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2912t⟩
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tl.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tr.values = true := by
  decide +kernel
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 3491833217
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c0f40fdc3f40c100c0c30c0070c1
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 3491993217
noncomputable def c2914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc0fdc3f400203070c100c0c30c00703d
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3f03cccf0fcf3f3f0cccf3f3ccff3
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2914t⟩
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 3492313217
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4cc1f30703dc0040c100c303030c30c1
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffcfc0ff3cc3f300fb03e33cf3f3
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 3492473217
noncomputable def c2916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb03d03f70fdc0040c100c0c3000070c1
noncomputable def c2916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2916t⟩
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  decide +kernel
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  decide +kernel
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 3492633217
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf8c02f00800233f7cfdc0080fdc30703dc00403030c3c3003070fd
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33fc0f333c3cf3fcc3f3cfcccf330fbc3ef3cfff3
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 3492793217
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc0fdc3f400203070c100c0c30c00703d
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffcfc0ff3cc3f330cfc3333cf3f3
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 3493113217
noncomputable def c2919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0f40fdc3f40c100c0c30c0070c1
noncomputable def c2919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2919t⟩
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tl.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tr.values = true := by
  decide +kernel
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 3493273217
noncomputable def c2920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb03d03f70fd30040c100c0c30c0070c1
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3f03cccf0fcf3f300f8cf3f3ccff3
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2920t⟩
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tl.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 3493433217
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80fdc3f403203070c100c0c30c00703d
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3f03cccf0fcf3f300f8cf3f3ccff3
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 3493593217
noncomputable def c2922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80fdc3f403203070c100c0c30c00703d
noncomputable def c2922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3f03cccf0fcf3f3f0cccf3f3ccff3
noncomputable def c2922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2922tl c2922tr
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2922t⟩
theorem c2922tl_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tl.values = true := by
  decide +kernel
theorem c2922tr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tr.values = true := by
  decide +kernel
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2922tl c2922tr (by decide +kernel) c2922tl_closed c2922tr_closed
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 3494073217
noncomputable def c2923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0f40fdc3f40c100c0c30c0070c1
noncomputable def c2923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2923tl c2923tr
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2923t⟩
theorem c2923tl_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tl.values = true := by
  decide +kernel
theorem c2923tr_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tr.values = true := by
  decide +kernel
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2923tl c2923tr (by decide +kernel) c2923tl_closed c2923tr_closed
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 3494393217
noncomputable def c2924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc0fdc3f403203070c100c0c30c00703d
noncomputable def c2924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfcfccff333cfcf30fcfff3
noncomputable def c2924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2924tl c2924tr
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2924t⟩
theorem c2924tl_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tl.values = true := by
  decide +kernel
theorem c2924tr_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tr.values = true := by
  decide +kernel
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2924tl c2924tr (by decide +kernel) c2924tl_closed c2924tr_closed
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 4771353217
noncomputable def c2925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3fcc3f3cfcfff300f80fdc3f40c100c0c30c30703e
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2925t⟩
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  decide +kernel
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 8611353257
noncomputable def c2926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c03e0fcc0c100c0c300c300fd
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2926t⟩
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  decide +kernel
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 8611353457
noncomputable def c2927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1ccf0f3c00c0c300cf3f3c
noncomputable def c2927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333c3f3c3f403ec0fb3f3
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2927t⟩
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tl.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tr.values = true := by
  decide +kernel
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 16291353217
noncomputable def c2928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc03e0fcfc3d00c0c3003040fd
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2928t⟩
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  decide +kernel
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 17571353237
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f403ec3f7cc103f4cfdc307c0c0304c3000c3030f0c0cc1
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfcfef0f8cfe0fcfff3
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 17571353297
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e33fbcfdc3f4cfd00f80c1c307c3000c0c30f0300fd
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfc33c0ccc330fcfff3
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 17571353337
noncomputable def c2931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0300c103f400c00c0c30f0c0c0c
noncomputable def c2931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3fffcfe00fbc3e33f83f3
noncomputable def c2931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2931tl c2931tr
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2931t⟩
theorem c2931tl_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tl.values = true := by
  decide +kernel
theorem c2931tr_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tr.values = true := by
  decide +kernel
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2931tl c2931tr (by decide +kernel) c2931tl_closed c2931tr_closed
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 17571353357
noncomputable def c2932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd00fbc3d03f4cfdf0300c100c0c30f0c0c3d
noncomputable def c2932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0fff0f8cfef3f8cff
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2932t⟩
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tl.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tr.values = true := by
  decide +kernel
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 17571353377
noncomputable def c2933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03f4cfdf3f7c0c00c0c30f0c00c1
noncomputable def c2933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f3f0f8cfef3f8cff
noncomputable def c2933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2933tl c2933tr
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2933t⟩
theorem c2933tl_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tl.values = true := by
  decide +kernel
theorem c2933tr_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tr.values = true := by
  decide +kernel
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2933tl c2933tr (by decide +kernel) c2933tl_closed c2933tr_closed
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 17571353437
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f7c3c00c0c30f0c00c1
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f3f0f8cfef3f8cff
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 17571353497
noncomputable def c2935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03f4cfdf3f7c3c00c0c30f0c00c1
noncomputable def c2935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f333fbcfef0cccff
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2935t⟩
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  decide +kernel
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 17571353537
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd03043c13ff3cfc0ff3ffc03f0c3cf0f3c3000c0c300fc0cfc
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffffe0fcc3ff0ff8cfef3fbc3ef3f403e03f8ffe
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 17571353557
noncomputable def c2937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f7c3c00c0c30f0c00c1
noncomputable def c2937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f3f0f8cfef3f8cff
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2937t⟩
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tl.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tr.values = true := by
  decide +kernel
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 17571353577
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f7c3c00c0c30f0c00c1
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f3f0f8cfef3f8cff
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 17571353597
noncomputable def c2939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03f4cfdf3f7c3c00c0c30f0c00c1
noncomputable def c2939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfe0fcfcff
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2939t⟩
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tl.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tr.values = true := by
  decide +kernel
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 21411353457
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f40fc10fff000c13c0f403fc0cff00ff0000c030300c3f00ffc
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff00fcc30ff0cffc003e00ff83ffd0cff4f3fd3fff40ffe
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 23971353237
noncomputable def c2941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb0c103f70fd3333ccc00c0c30c0300c1
noncomputable def c2941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3fcfff333fc3f3cff8ffefffb3f3
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2941t⟩
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tl.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tr.values = true := by
  decide +kernel
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 23971353277
noncomputable def c2942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f80fdc3f403ef3300c100c0c3033330c1
noncomputable def c2942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3fcfff333fc3f3cff8ffefffb3f3
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2942t⟩
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tl.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tr.values = true := by
  decide +kernel
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 23971353437
noncomputable def c2943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1003f4f3fcfc3f033fcfcff3f03c0c3f3f030000c030303c0f0f0fc
noncomputable def c2943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ff00fcc30ff0cffc3ffe3fff803fefc3f4003e03ffbfffe
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2943t⟩
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tl.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tr.values = true := by
  decide +kernel
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 23971353457
noncomputable def c2944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03e0ff83f30307c3d00c0c3033f00fd
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2944t⟩
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  decide +kernel
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 1059353237
noncomputable def c2945tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc030ff000303f000c303030c33f0
noncomputable def c2945tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304fcc03043cc03330cc33333cc
noncomputable def c2945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2945tll c2945tlr
noncomputable def c2945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcc3fe03fb0fecff803e0ff73fd03f43c1cf04fc1c3f703e
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2945t⟩
theorem c2945tll_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tll.values = true := by
  decide +kernel
theorem c2945tlr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tlr.values = true := by
  decide +kernel
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2945tll c2945tlr (by decide +kernel) c2945tll_closed c2945tlr_closed
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tr.values = true := by
  decide +kernel
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 1059353257
noncomputable def c2946tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f400fd0ff3000c103f0403cc0cf300ff0000c030300c3300fcc
noncomputable def c2946tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff30c3cc03f30cfcc003e00ff80ffd00ff4c3fd33ff40ffe
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2946t⟩
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946tl.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946tr.values = true := by
  decide +kernel
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 1059513277
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb00200f83fd03f70fdcff40fe
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 1059673277
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c100073cc3f300c13330ff030303f000c0c30cfc03cc
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f30ff80fec3fb3fe00f8002c0083fd03f70fdcff703e
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 1059833277
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb00200fb3fdc3f43fd00080fe
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 1059993277
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f04fcc0f333cc0304c0ccfc0ff0c3c003030c00f00fc0ccc
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8033c0fb00200f83fd03f70fdcff40fe
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 1060313277
noncomputable def c2951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb00200f83fd03f70fdcff40fe
noncomputable def c2951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2951tl c2951tr
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2951t⟩
theorem c2951tl_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tl.values = true := by
  decide +kernel
theorem c2951tr_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tr.values = true := by
  decide +kernel
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2951tl c2951tr (by decide +kernel) c2951tl_closed c2951tr_closed
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 1060473277
noncomputable def c2952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c130073cc3f300c13330ff030303f000c0c30cfc03cc
noncomputable def c2952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb00200f83fd03f70fdcff40fe
noncomputable def c2952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2952tl c2952tr
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2952t⟩
theorem c2952tl_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tl.values = true := by
  decide +kernel
theorem c2952tr_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tr.values = true := by
  decide +kernel
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2952tl c2952tr (by decide +kernel) c2952tl_closed c2952tr_closed
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 1060633277
noncomputable def c2953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0f8c0200fb3fdc3f43fdc0080fe
noncomputable def c2953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2953tl c2953tr
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2953t⟩
theorem c2953tl_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tl.values = true := by
  decide +kernel
theorem c2953tr_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tr.values = true := by
  decide +kernel
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2953tl c2953tr (by decide +kernel) c2953tl_closed c2953tr_closed
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 1060793277
noncomputable def c2954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f04fcc0f333cc03070cc30300cccfc003030c03f03fc0ccc
noncomputable def c2954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8c33c0fb00200f83fd03f70fdcff40fe
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2954t⟩
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tl.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tr.values = true := by
  decide +kernel
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 1061113277
noncomputable def c2955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb03200f83fd03f70fdcff40fe
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2955t⟩
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tl.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tr.values = true := by
  decide +kernel
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 1061273277
noncomputable def c2956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c130073cc3f300c13330ff030303f000c0c30cfc03cc
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb03200f83fd03f70fdcff40fe
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2956t⟩
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tl.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 1061433277
noncomputable def c2957tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccccf3030cccffc3300ccc3330ff033fc33030000c0303003fc03ff0
noncomputable def c2957tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdc03f43fc1c3f04cfc1cff0400c1c03043fccc3f30cfcccff300fc1
noncomputable def c2957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c2957tll c2957tlr
noncomputable def c2957trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fe30ff8c0fe000f8c03e00ffb30323c0c8cffd03ff70ffd300cbf032
noncomputable def c2957trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff303fcf0ff333fccc3f30cfcc03f3c3ff8cffec0fcf33f3
noncomputable def c2957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2957trl c2957trr
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30ccc00), c2957t⟩
theorem c2957tll_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tll.values = true := by
  decide +kernel
theorem c2957tlr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tlr.values = true := by
  decide +kernel
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c2957tll c2957tlr (by decide +kernel) c2957tll_closed c2957tlr_closed
theorem c2957trl_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957trl.values = true := by
  decide +kernel
theorem c2957trr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957trr.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2957trl c2957trr (by decide +kernel) c2957trl_closed c2957trr_closed
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 1061593277
noncomputable def c2958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f04fcc0f333cc03070cc30300cccfc003030c03f03fc0ccc
noncomputable def c2958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8c33c0fb03200f83fd03f70fdcff40fe
noncomputable def c2958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2958tl c2958tr
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2958t⟩
theorem c2958tl_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tl.values = true := by
  decide +kernel
theorem c2958tr_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tr.values = true := by
  decide +kernel
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2958tl c2958tr (by decide +kernel) c2958tl_closed c2958tr_closed
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 1061913277
noncomputable def c2959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c13f303cccf300c130333f03fc0cf000c0c300fc0ccc
noncomputable def c2959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb03200f83fd03f70fdcff40fe
noncomputable def c2959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2959tl c2959tr
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2959t⟩
theorem c2959tl_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tl.values = true := by
  decide +kernel
theorem c2959tr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tr.values = true := by
  decide +kernel
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2959tl c2959tr (by decide +kernel) c2959tl_closed c2959tr_closed
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 1062073277
noncomputable def c2960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c133043c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb03200f83fd03f70fdcff40fe
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2960t⟩
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tl.values = true := by
  decide +kernel
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tr.values = true := by
  decide +kernel
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 1062233277
noncomputable def c2961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0f8cf200fb3fdc3f43fdc0c80fe
noncomputable def c2961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2961tl c2961tr
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2961t⟩
theorem c2961tl_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tl.values = true := by
  decide +kernel
theorem c2961tr_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tr.values = true := by
  decide +kernel
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2961tl c2961tr (by decide +kernel) c2961tl_closed c2961tr_closed
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 1062393277
noncomputable def c2962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc3fecff83f303f803ec0fb3fdc3f43fdc0cb0fe
noncomputable def c2962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2962tl c2962tr
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2962t⟩
theorem c2962tl_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tl.values = true := by
  decide +kernel
theorem c2962tr_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tr.values = true := by
  decide +kernel
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2962tl c2962tr (by decide +kernel) c2962tl_closed c2962tr_closed
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 3619353297
noncomputable def c2963tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c9c0000e3400200038a5011353d572000000032010001168c8040448071934011355c64d00000e2d1800000000060004480001800000b8b460004480f55c8
noncomputable def c2963tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x899000374722647aadd1c00055716932264001eaec8991ea7abb000838b52380022e2d48e4c9c03d4eb532754f53ad000800012380000071693
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 569030821) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x153d407ad57100e2b8b47169eab3d4e001c0018000), (unpackWindows 4 3 5 0x226402240020000), c2963t⟩
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tl.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tr.values = true := by
  decide +kernel
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 569030821) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 4899353297
noncomputable def c2964tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10e37cd300043806f82c010f34be0b00000deb180000000006000438000180830e000060000025eb180
noncomputable def c2964tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c18000de740003d632010008000de760c3cd2f84c010e97cd3020c3a5f34c0830e01be1300000003201
noncomputable def c2964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2251517015232) c2964tll c2964tlr
noncomputable def c2964trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1bd64cf060df33a63c1897cce980020deb38e3c18f9a5e74002000038e3c180000e3800225eb38e
noncomputable def c2964trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x61e0f9a58fd878000363f21e0f9a58fd8784d2f9b321e001be6cd878006f9b321e134be6cc878000363f
noncomputable def c2964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80934291) c2964trl c2964trr
noncomputable def c2964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 602314653) c2964tl c2964tr
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x25f31be734bc037a5eb1bd6f9a40018000), (unpackWindows 7 3 5 0xc3c08781e0c830e021c0020000), c2964t⟩
theorem c2964tll_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tll.values = true := by
  decide +kernel
theorem c2964tlr_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tlr.values = true := by
  decide +kernel
theorem c2964tl_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2251517015232) c2964tll c2964tlr (by decide +kernel) c2964tll_closed c2964tlr_closed
theorem c2964trl_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964trl.values = true := by
  decide +kernel
theorem c2964trr_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964trr.values = true := by
  decide +kernel
theorem c2964tr_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80934291) c2964trl c2964trr (by decide +kernel) c2964trl_closed c2964trr_closed
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 602314653) c2964tl c2964tr (by decide +kernel) c2964tl_closed c2964tr_closed
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 16419353297
noncomputable def c2965t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22640036b5c8990007abf2264000df1c0020e2b48e4caa0001ad4002000048e000001c564d32a800069d0001158c805327800038d011201c64b00000000180011200006000000e2b1800000000c80400200038a5
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238ac0018000), (unpackWindows 4 3 5 0x226402240020000), c2965t⟩
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965t.values = true := by
  decide +kernel
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 24099353437
noncomputable def c2966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffc0fff0fffc3cff3f0fc0cff3f3fc0c3f0f03cfc0f3f030000c0303003fc0f0fc
noncomputable def c2966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff00fccfffeffff833ff03ff8003e00ff8f0fd03f0400fdfc3f43ffe
noncomputable def c2966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2966tl c2966tr
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2966t⟩
theorem c2966tl_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tl.values = true := by
  decide +kernel
theorem c2966tr_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tr.values = true := by
  decide +kernel
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2966tl c2966tr (by decide +kernel) c2966tl_closed c2966tr_closed
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 3619353457
noncomputable def c2967tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10cff00ffc0fff030fc000c0303003fc003fc
noncomputable def c2967tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff4f0fd00ff4c0fd300f4f03d003f430fd
noncomputable def c2967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c2967tll c2967tlr
noncomputable def c2967trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3000f803fe03ff83ffd3cff40ffd33ff4fffd
noncomputable def c2967trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf03f3c30cf0cfcc0ff30ffcc03cf
noncomputable def c2967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2967trl c2967trr
noncomputable def c2967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2967tl c2967tr
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2967t⟩
theorem c2967tll_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tll.values = true := by
  decide +kernel
theorem c2967tlr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tlr.values = true := by
  decide +kernel
theorem c2967tl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c2967tll c2967tlr (by decide +kernel) c2967tll_closed c2967tlr_closed
theorem c2967trl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trl.values = true := by
  decide +kernel
theorem c2967trr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trr.values = true := by
  decide +kernel
theorem c2967tr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2967trl c2967trr (by decide +kernel) c2967trl_closed c2967trr_closed
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2967tl c2967tr (by decide +kernel) c2967tl_closed c2967tr_closed
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 10019353457
noncomputable def c2968tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccf40f3d3c0f400c103f04033d0cff030fc0f3f003f0000c0303003fc03ffc
noncomputable def c2968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c33c0cf300fcc3ccf00ff8fffd000f8fcfd003f4f0fd3cff40ffe
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2968t⟩
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tl.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tr.values = true := by
  decide +kernel
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 11299353457
noncomputable def c2969tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f4f0fd03f043ffc00304f03d0c3f00ff00ffc030f0000c030300cfc033fc
noncomputable def c2969tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c0ff303ff803f30c33c033e03cf8fffd3cff40ffd000f803fe
noncomputable def c2969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2969tl c2969tr
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2969t⟩
theorem c2969tl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tl.values = true := by
  decide +kernel
theorem c2969tr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tr.values = true := by
  decide +kernel
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2969tl c2969tr (by decide +kernel) c2969tl_closed c2969tr_closed
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 16419353457
noncomputable def c2970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f400c103f04f03d0c3f033fc000c0303003fc03ffc
noncomputable def c2970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00fcc30ff0cffc03fe3cff4fffd000f80ffe
noncomputable def c2970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2970tl c2970tr
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2970t⟩
theorem c2970tl_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tl.values = true := by
  decide +kernel
theorem c2970tr_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tr.values = true := by
  decide +kernel
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2970tl c2970tr (by decide +kernel) c2970tl_closed c2970tr_closed
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 18979353457
noncomputable def c2971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff4f0fd3cff7f03d03f04f03d003f43ffcfc3f033fc0c3f000300c0c00ff03c3f000c1
noncomputable def c2971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff3cffff0ff0cffff3ff0c3fcf03ffc0fff03300ff80ffe00fccf0ff
noncomputable def c2971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2971tl c2971tr
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2971t⟩
theorem c2971tl_closed : every (GhostNGram.checkLocal c2971M c2971S 2) c2971tl.values = true := by
  decide +kernel
theorem c2971tr_closed : every (GhostNGram.checkLocal c2971M c2971S 2) c2971tr.values = true := by
  decide +kernel
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 2) c2971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2971tl c2971tr (by decide +kernel) c2971tl_closed c2971tr_closed
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 21539353457
noncomputable def c2972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f40fc10fff000c13c0f403fc0cff00ff0000c030300c3f00ffc
noncomputable def c2972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff00fcc30ff0cffc003e00ff83ffd0cff4f3fd3fff40ffe
noncomputable def c2972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2972tl c2972tr
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2972t⟩
theorem c2972tl_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tl.values = true := by
  decide +kernel
theorem c2972tr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tr.values = true := by
  decide +kernel
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2972tl c2972tr (by decide +kernel) c2972tl_closed c2972tr_closed
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 22819353457
noncomputable def c2973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd3c3f400c103f04f03d0c3f033fc000c0303003fc03ffc
noncomputable def c2973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc03f303fcc30ff000f803fe3cff40ffd3fff40ffe
noncomputable def c2973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2973tl c2973tr
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2973t⟩
theorem c2973tl_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tl.values = true := by
  decide +kernel
theorem c2973tr_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tr.values = true := by
  decide +kernel
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2973tl c2973tr (by decide +kernel) c2973tl_closed c2973tr_closed
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 24099353457
noncomputable def c2974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f400c103f04f03d0c3f033fc000c0303003fc03ffc
noncomputable def c2974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00fcc30ff0cffc03fe3cff4fffd000f80ffe
noncomputable def c2974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2974tl c2974tr
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2974t⟩
theorem c2974tl_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974tl.values = true := by
  decide +kernel
theorem c2974tr_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974tr.values = true := by
  decide +kernel
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2974tl c2974tr (by decide +kernel) c2974tl_closed c2974tr_closed
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 25379353457
noncomputable def c2975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd3c3f400c103f04f03d0c3f033fc000c0303003fc03ffc
noncomputable def c2975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc30ff00ffc33ff03ff803f33fff4003e00ff80ff3
noncomputable def c2975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2975tl c2975tr
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2975t⟩
theorem c2975tl_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975tl.values = true := by
  decide +kernel
theorem c2975tr_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975tr.values = true := by
  decide +kernel
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2975tl c2975tr (by decide +kernel) c2975tl_closed c2975tr_closed
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 1059673477
noncomputable def c2976tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc804c4300002017a4c0000805737800048c000000006000458000180000038b460004580719b4
noncomputable def c2976tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c5a4c0020e2d58e22e6000df1a6f480003020008000e2b4862000030249880000c08002000058e
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73019905) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 10 3 5 0x8b9ae6f011737a5e931886498843100020000), c2976t⟩
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tl.values = true := by
  decide +kernel
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tr.values = true := by
  decide +kernel
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73019905) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 1059833477
noncomputable def c2977t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1c5a4c0020e2d58e22e6000df1a6f48000302498c0000c09e9300003020008000163800200038ad0000000c80400045a32015cde00012300000000180011600006000000e2d180011601c66d0c630000302
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 9 3 5 0x11735cde022e6f4bd26498c63180020000), c2977t⟩
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977t.values = true := by
  decide +kernel
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 1060313477
noncomputable def c2978tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc80577880126b4011601d6ef1778800048c00000000600045800018000003abc60177880066a4
noncomputable def c2978tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d5e4ef16800094a22ee000e3580020eaf58e0008000eab6f1480003020008000163af16800091a
noncomputable def c2978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059265) c2978tl c2978tr
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3abc0018000), (unpackWindows 5 3 5 0x11775de2022c0020000), c2978t⟩
theorem c2978tl_closed : every (GhostNGram.checkLocal c2978M c2978S 2) c2978tl.values = true := by
  decide +kernel
theorem c2978tr_closed : every (GhostNGram.checkLocal c2978M c2978S 2) c2978tr.values = true := by
  decide +kernel
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 2) c2978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059265) c2978tl c2978tr (by decide +kernel) c2978tl_closed c2978tr_closed
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 1061273477
noncomputable def c2979tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc804e4380002017a4e0000805737800048c000000006000458000180000038b460004580719b4
noncomputable def c2979tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c5a4c0020e2d58e22e6000df1a6f480003820008000e2b4872000038249c80000e08002000058e
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73019905) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 10 3 5 0x8b9ae6f011737a5e939c8749c843900020000), c2979t⟩
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tl.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tr.values = true := by
  decide +kernel
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73019905) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 1061433477
noncomputable def c2980t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1c5a4c0020e2d58e22e6000df1a6f4800038249ce0000e09e9380003820008000163800200038ad0000000c80400045a32015cde00012300000000180011600006000000e2d180011601c66d0e738000382
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 9 3 5 0x11735cde022e6f4bd2749ce739c0020000), c2980t⟩
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 2) c2980t.values = true := by
  decide +kernel
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 1062233477
noncomputable def c2981tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55e32010008000eab6f16800099c011601d6ef000000032015de20001231ad6800099c00000000600045800018000003abc6022d6800099c
noncomputable def c2981tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d5e4e2d680076cebc5a001db388bb80038d600083abd63977880076a66b660000e0a2d9800038200080001639ad680076ce
noncomputable def c2981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235318334338) c2981tl c2981tr
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3abc0018000), (unpackWindows 8 3 5 0x22eebbc6f16c5ad6b5a022c0020000), c2981t⟩
theorem c2981tl_closed : every (GhostNGram.checkLocal c2981M c2981S 2) c2981tl.values = true := by
  decide +kernel
theorem c2981tr_closed : every (GhostNGram.checkLocal c2981M c2981S 2) c2981tr.values = true := by
  decide +kernel
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 2) c2981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235318334338) c2981tl c2981tr (by decide +kernel) c2981tl_closed c2981tr_closed
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 3619353497
noncomputable def c2982tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4aec0001e7400000032010001368c805358000038d011207e56b00448073ab4000000006000448000180000039b460004480f95d4
noncomputable def c2982tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x895800fb67226a000e13c895800fcdb2256001ed9c00000736934aec0001ef4002000048e000839b523889a8007cc3
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536885669) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x39800f1cda001c0018000), (unpackWindows 5 3 5 0x1135225602240020000), c2982t⟩
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982tl.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982tr.values = true := by
  decide +kernel
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536885669) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 16419353497
noncomputable def c2983t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22660036b5c8998007abf2266000df1c0020e2b48e4cea0001ad4002000048e000001c564d33a800069d0001158c805337800038d011201c66b00000000180011200006000000e2b1800000000c80400200038a5
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238ac0018000), (unpackWindows 4 3 5 0x226602240020000), c2983t⟩
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 2) c2983t.values = true := by
  decide +kernel
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 1123353237
noncomputable def c2984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cf30ccc0f30fcc033300c3030c3000c303000330cc
noncomputable def c2984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f30ff80fec3fb3fe00f83fdcff40fdcf04fc1c3f703e
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2984t⟩
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tl.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tr.values = true := by
  decide +kernel
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 1123353257
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd00ff40fc1300f400fd0cf303fcc000c030300c33000c1
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc03f30cfcc0ff300ff80ffe03ff4cffd000f830f3
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 2) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 2) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 2) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 1123353277
noncomputable def c2986tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22c8a5e963c012237a58f22c88de963c012297a58f0048800363c0000000060004380001808b0e00006022c8800363c
noncomputable def c2986tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x645837a5f140020de97c5245837a5f14916000379d000037ac80400025eb2010008000de75916000379d
noncomputable def c2986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2986tll c2986tlr
noncomputable def c2986trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2458f4be298916006f8a6645801be298916000038e245897a5f1591625e97c500080000e39916000038e
noncomputable def c2986trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b22f4bd2ce2c8806f4b30122f4bd2cc0003d2f593000801be2b80023d2f8ae000001bd64c048806f4b3
noncomputable def c2986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723956656294) c2986trl c2986trr
noncomputable def c2986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 576624581) c2986tl c2986tr
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1e97806f4bd237a40018000), (unpackWindows 6 3 5 0x22c88091645848b00020000), c2986t⟩
theorem c2986tll_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986tll.values = true := by
  decide +kernel
theorem c2986tlr_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986tlr.values = true := by
  decide +kernel
theorem c2986tl_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2986tll c2986tlr (by decide +kernel) c2986tll_closed c2986tlr_closed
theorem c2986trl_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986trl.values = true := by
  decide +kernel
theorem c2986trr_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986trr.values = true := by
  decide +kernel
theorem c2986tr_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723956656294) c2986trl c2986trr (by decide +kernel) c2986trl_closed c2986trr_closed
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 576624581) c2986tl c2986tr (by decide +kernel) c2986tl_closed c2986tr_closed
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 3683353397
noncomputable def c2987t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c003e00ff803f3003040fc1000c030300c33000fd
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2987t⟩
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987t.values = true := by
  decide +kernel
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c2988M : Machine 4 := unpackMachine4 16483353397
noncomputable def c2988tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8000de74914000379d000037ac806289aeab6540000000c8040002eab2018a2637ad952289800363c012637ad95228380001800000000060004380001800126000d8f0049aeab654
noncomputable def c2988tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11142eabac500080000e380022eabac5245037aeb151140debac52450baaeb14048aeab4318a22baad0c40488deb4310122000d0c628880034318a2237ad0c40020debac5
noncomputable def c2988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173599827869) c2988tll c2988tlr
noncomputable def c2988trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x155d564c048806f5a3000001bd64c91455759ae445155d66b80003d755934450f5d66b80023d759ae2450f5d66b8914006f9ae44500000e38002006f9ae445001be6b800255759ae
noncomputable def c2988trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x914556c8cf445155b233d1143d6c8cf0008f5b233c9143d6c8cf000955b233c002006c8cf245001b233c048d5755a30122f5d568e288bd755a38a2355d568d114006c8cf
noncomputable def c2988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2373104104867) c2988trl c2988trr
noncomputable def c2988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 623844000654) c2988tl c2988tr
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x155d5eba806f5d5637ac0018000), (unpackWindows 6 3 5 0x22888091445048a00020000), c2988t⟩
theorem c2988tll_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tll.values = true := by
  decide +kernel
theorem c2988tlr_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tlr.values = true := by
  decide +kernel
theorem c2988tl_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173599827869) c2988tll c2988tlr (by decide +kernel) c2988tll_closed c2988tlr_closed
theorem c2988trl_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988trl.values = true := by
  decide +kernel
theorem c2988trr_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988trr.values = true := by
  decide +kernel
theorem c2988tr_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2373104104867) c2988trl c2988trr (by decide +kernel) c2988trl_closed c2988trr_closed
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 623844000654) c2988tl c2988tr (by decide +kernel) c2988tl_closed c2988tr_closed
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 11363353437
noncomputable def c2989tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xccdb5dd76e004baf75db83cdb5dd76e0f36af75db8ccda01af6e004b806bdb8ccdabdd76e333380039ac26660000e30f3380039ac0112000060000000001803cce0000603333800018099e60000e30f36806bdb8
noncomputable def c2989tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xeb120126675dd4fb000000032012666bdd4fb0999806b3ec99e6bdd4fb2679d7753ec0133baee750f33eebb9d4cccfbaee7533338d7b9d40132000e750f338d7b9d4013235ee752679806b3ec
noncomputable def c2989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20358585784) c2989tll c2989tlr
noncomputable def c2989trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20075cc699e7bab9a78999eeae69e99e635b9a780026ebbadd000800012389998d6e69e2667baeead49998d7bab599e7baeead40020003aa599e6000d674999800359d99e635eead40020d7badd
noncomputable def c2989trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4cd77574f3ccf5dd5d3f333d77574fcccebdd5d3c04c806b74f3ccebdd5d3c04caf7574f3cce01add3c0002f7589300015dd624c0026eaebe600095dd73180020d6ebe6000001d624f333806b74f
noncomputable def c2989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 586636486) c2989trl c2989trr
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116068865) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdd7635eebbaaf7500ea01ac0018000), (unpackWindows 7 3 5 0x264999ccf3ccce799c0020000), c2989t⟩
theorem c2989tll_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tll.values = true := by
  decide +kernel
theorem c2989tlr_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tlr.values = true := by
  decide +kernel
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20358585784) c2989tll c2989tlr (by decide +kernel) c2989tll_closed c2989tlr_closed
theorem c2989trl_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989trl.values = true := by
  decide +kernel
theorem c2989trr_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989trr.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 586636486) c2989trl c2989trr (by decide +kernel) c2989trl_closed c2989trr_closed
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116068865) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 24163353437
noncomputable def c2990tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103f04f3fcfc3f033fcfcff3f03c0c3f3f030000c030303c0f0f0fc
noncomputable def c2990tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ffffff803f30cffc0ffe0fff8003e3c3f7f0fd00ff8fffe
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2990t⟩
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 2) c2990tl.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 2) c2990tr.values = true := by
  decide +kernel
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 2) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 3683353457
noncomputable def c2991tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c3fd303f4f03d003f4f0fd03f043ffc0030430fc000c030300cff0c03d
noncomputable def c2991tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0ffcc33f303fcc30cf0c3cc03fe03ff8fffd03ff4cffd000f803f3
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2991t⟩
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tl.values = true := by
  decide +kernel
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tr.values = true := by
  decide +kernel
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 4963353457
noncomputable def c2992tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12f99e5f3000000032018aa399e5f32ea88e797cc012e39e5f32ea8e6797cc012e000df322a880037ccbaa2000df322a88000180000000006000448000180baa200006022a88e797cc
noncomputable def c2992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x266799dd545e01ceb9497566799c525d439e671551566799c5000839e677551500039c525d4000e714977800038d000199b4805517800038d0008000e6955150e799c5
noncomputable def c2992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15127041) c2992tll c2992tlr
noncomputable def c2992trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x13ccda4e2a88073cab25d53cce35897500738d654553cce358000007369300093cceed8975000089e000801ceed8002000048e545f3cceb94977cf33ae55454000227951500738d6
noncomputable def c2992trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ea8e67553f012f99d54fc04b8e7553f8aa239d54feea88e7553f8aa399d54fe2a8800753fbaa2001d4feea8cf33cab012e01cf2ae2a8cf33cab012f3ccf2ac04b800753f
noncomputable def c2992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206327778475) c2992trl c2992trr
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 650553801445) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x333c8e799e6601cc0018000), (unpackWindows 7 3 5 0x25eea8c55125d4a8a80020000), c2992t⟩
theorem c2992tll_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tll.values = true := by
  decide +kernel
theorem c2992tlr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tlr.values = true := by
  decide +kernel
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15127041) c2992tll c2992tlr (by decide +kernel) c2992tll_closed c2992tlr_closed
theorem c2992trl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992trl.values = true := by
  decide +kernel
theorem c2992trr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992trr.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206327778475) c2992trl c2992trr (by decide +kernel) c2992trl_closed c2992trr_closed
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 650553801445) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 6243353457
noncomputable def c2993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc13c0f4cfc103f070fc10ff0400c1c030430fc000c03030cc3f0c0c1
noncomputable def c2993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33cc3f300fcf03f33003f03fe30ffb003ec03f4003e00ffb0033
noncomputable def c2993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2993tl c2993tr
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2993t⟩
theorem c2993tl_closed : every (GhostNGram.checkLocal c2993M c2993S 2) c2993tl.values = true := by
  decide +kernel
theorem c2993tr_closed : every (GhostNGram.checkLocal c2993M c2993S 2) c2993tr.values = true := by
  decide +kernel
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 2) c2993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2993tl c2993tr (by decide +kernel) c2993tl_closed c2993tr_closed
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 8803353457
noncomputable def c2994tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x257803b2b32bc98eef8ac01363bbe2b2bc9bd6f8ac000000006000448000180af26000060004dbd6f8ac
noncomputable def c2994tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8bcb2bb004d80038dc000803b2bb395e5f2cacc2578bcb2b3395e2f2cacc25797cb2b32bc980038dc
noncomputable def c2994tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3942244076236) c2994tlll c2994tllr
noncomputable def c2994tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf2a001f8c40020003ba5012a001f8c7938800038d0000000c8040003d6f20100003bbc8049b8800038d
noncomputable def c2994tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe4e201df2f7938ddebcbd26e377af2f7938adebcbdaf2af5e78c404a8ef9e31af2a3be78c49b8adebcbd
noncomputable def c2994tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20062903857) c2994tlrl c2994tlrr
noncomputable def c2994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 636668652) c2994tll c2994tlr
noncomputable def c2994trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5783bbd7540020eef5d525783bbd75495e3d6f5d52578000ef3795e0003bcd0008f5bd75795e3d6f5d5
noncomputable def c2994trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x257977ae79895e2deb9e6e578b7ae7980025debdbe2578000267b95e000099e0008b7af6f80020077dbe
noncomputable def c2994trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c2994trll c2994trlr
noncomputable def c2994trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf26f5e591ebc980076470136001d91c0005deb793257801de79b95e00779e60000b7ade4c0000077793
noncomputable def c2994trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf2a01ddfcebcaddeb7f3012a01ddfcebcaadeb7f3af263be591c04d8ef9647012ab7adfcc04addeb7f3
noncomputable def c2994trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20868208199) c2994trrl c2994trrr
noncomputable def c2994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3942341589478) c2994trl c2994trr
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 668002122941) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x77cbd7900ee3bbdeb7ddeb5bd6001c0018000), (unpackWindows 8 3 5 0xe5784af004dd795012b5e4c0020000), c2994t⟩
theorem c2994tlll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlll.values = true := by
  decide +kernel
theorem c2994tllr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tllr.values = true := by
  decide +kernel
theorem c2994tll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3942244076236) c2994tlll c2994tllr (by decide +kernel) c2994tlll_closed c2994tllr_closed
theorem c2994tlrl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlrl.values = true := by
  decide +kernel
theorem c2994tlrr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlrr.values = true := by
  decide +kernel
theorem c2994tlr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20062903857) c2994tlrl c2994tlrr (by decide +kernel) c2994tlrl_closed c2994tlrr_closed
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 636668652) c2994tll c2994tlr (by decide +kernel) c2994tll_closed c2994tlr_closed
theorem c2994trll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trll.values = true := by
  decide +kernel
theorem c2994trlr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trlr.values = true := by
  decide +kernel
theorem c2994trl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c2994trll c2994trlr (by decide +kernel) c2994trll_closed c2994trlr_closed
theorem c2994trrl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trrl.values = true := by
  decide +kernel
theorem c2994trrr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trrr.values = true := by
  decide +kernel
theorem c2994trr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20868208199) c2994trrl c2994trrr (by decide +kernel) c2994trrl_closed c2994trrr_closed
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3942341589478) c2994trl c2994trr (by decide +kernel) c2994trl_closed c2994trr_closed
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 668002122941) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 11363353457
noncomputable def c2995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd3c3f40fc10fff000c13c0f43ff00c3f030f0000c030300cfc033fc
noncomputable def c2995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c0ff303ff803f30c33c033e03cf8fffd3cff40ffd000f803fe
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2995t⟩
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tl.values = true := by
  decide +kernel
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tr.values = true := by
  decide +kernel
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 12643353457
noncomputable def c2996tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f400c103f04f03d0ccc030fc000c030300f0c03cfc
noncomputable def c2996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c03f300c3c30cf030f803fe003f40cfd000f80c33
noncomputable def c2996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2996tl c2996tr
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c2996t⟩
theorem c2996tl_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tl.values = true := by
  decide +kernel
theorem c2996tr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tr.values = true := by
  decide +kernel
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2996tl c2996tr (by decide +kernel) c2996tl_closed c2996tr_closed
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 16483353457
noncomputable def c2997t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30c3fc00fd000f803fe003040fc1000c030300c3f0f03d
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2997t⟩
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997t.values = true := by
  decide +kernel
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 19043353457
noncomputable def c2998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf800fd3c3f7f0fd003040fc1000c030300c3f0f03d
noncomputable def c2998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0ff0cffcf3fffc0fc30fffc0cc03f33c0fcf0ff
noncomputable def c2998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2998tl c2998tr
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2998t⟩
theorem c2998tl_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tl.values = true := by
  decide +kernel
theorem c2998tr_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tr.values = true := by
  decide +kernel
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2998tl c2998tr (by decide +kernel) c2998tl_closed c2998tr_closed
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 21603353457
noncomputable def c2999tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f40fc10fff000c13c0f403fc0cff00ff0000c030300c3f00ffc
noncomputable def c2999tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff00fcc30ff0cffc003e00ff83ffd0cff4f3fd3fff40ffe
noncomputable def c2999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2999tl c2999tr
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2999t⟩
theorem c2999tl_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tl.values = true := by
  decide +kernel
theorem c2999tr_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tr.values = true := by
  decide +kernel
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2999tl c2999tr (by decide +kernel) c2999tl_closed c2999tr_closed
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 22883353457
noncomputable def c3000tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd00ff40fc13c0f400fd0cff03ffc000c030300c3f000c1
noncomputable def c3000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc0ff30c3fc33ff00ff80ffe03ff4fffd000f803f3
noncomputable def c3000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3000tl c3000tr
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3000t⟩
theorem c3000tl_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000tl.values = true := by
  decide +kernel
theorem c3000tr_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000tr.values = true := by
  decide +kernel
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3000tl c3000tr (by decide +kernel) c3000tl_closed c3000tr_closed
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 24163353457
noncomputable def c3001t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30c3fc00fd000f803fe003040fc1000c030300c3f0f03d
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3001t⟩
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 2) c3001t.values = true := by
  decide +kernel
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 25443353457
noncomputable def c3002tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd3cff40fc13c0f400fd0cff03ffc000c030300c3f000c1
noncomputable def c3002tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03ff0cffc0fff00fcc0ff3000f803fe03ff830ff
noncomputable def c3002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c3002tl c3002tr
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3002t⟩
theorem c3002tl_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002tl.values = true := by
  decide +kernel
theorem c3002tr_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002tr.values = true := by
  decide +kernel
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c3002tl c3002tr (by decide +kernel) c3002tl_closed c3002tr_closed
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 2403353477
noncomputable def c3003tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fcc03f0c0fc0c3f3f030000c030303c0c000fc
noncomputable def c3003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f73fc1003f4cfc1c03040fc1c3f043fc1
noncomputable def c3003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3003tll c3003tlr
noncomputable def c3003trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff8f03e00ff8303ecc3f4f0fd000fb303e
noncomputable def c3003trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3cc3cf0cf3c03cf00fcf03f330fcf03cf
noncomputable def c3003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c3003trl c3003trr
noncomputable def c3003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3003tl c3003tr
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3003t⟩
theorem c3003tll_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tll.values = true := by
  decide +kernel
theorem c3003tlr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tlr.values = true := by
  decide +kernel
theorem c3003tl_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3003tll c3003tlr (by decide +kernel) c3003tll_closed c3003tlr_closed
theorem c3003trl_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003trl.values = true := by
  decide +kernel
theorem c3003trr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003trr.values = true := by
  decide +kernel
theorem c3003tr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c3003trl c3003trr (by decide +kernel) c3003trl_closed c3003trr_closed
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3003tl c3003tr (by decide +kernel) c3003tl_closed c3003tr_closed
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 3683353477
noncomputable def c3004tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3201000038ac80404980036c4012637d5b10049d5f56c49b66000daf26d98df56bc0000000060004380001809b4e00006026d9d5f56bc
noncomputable def c3004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20df58cd24da37d6335b340df57c524d157d5f15b3455f57c524d0000df15b3400037c50008000e274936800389d6cda000e2749340df57c5
noncomputable def c3004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90354177) c3004tll c3004tlr
noncomputable def c3004trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b36806f9d624dafabe75800200719ae0008fac66b8936806f9d600080000e38936800038e000957d6334936d5f58cd6cdb57d6335b36800038e
noncomputable def c3004trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b66fac50dc04980714379b6601c50dc049beb14379b6601bea8c049beafaa3000001c564c0003eb1593012601bea8e6d9beafaa3
noncomputable def c3004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870121335254) c3004trl c3004trr
noncomputable def c3004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870070241485) c3004tl c3004tr
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xabea37d5f5880717d5e01bc0018000), (unpackWindows 6 3 5 0x26d980936cda49b40020000), c3004t⟩
theorem c3004tll_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tll.values = true := by
  decide +kernel
theorem c3004tlr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tlr.values = true := by
  decide +kernel
theorem c3004tl_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90354177) c3004tll c3004tlr (by decide +kernel) c3004tll_closed c3004tlr_closed
theorem c3004trl_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004trl.values = true := by
  decide +kernel
theorem c3004trr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004trr.values = true := by
  decide +kernel
theorem c3004tr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870121335254) c3004trl c3004trr (by decide +kernel) c3004trl_closed c3004trr_closed
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870070241485) c3004tl c3004tr (by decide +kernel) c3004tl_closed c3004tr_closed
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 6243353477
noncomputable def c3005tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f700fd0ff070fc133f073fc1c030730fc00307f030000c030300c3f00fc1
noncomputable def c3005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cfccf3f000fc0fccc3f33033cc3fe000cc03fe000f8f03ec0ff803f3
noncomputable def c3005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3005tl c3005tr
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3005t⟩
theorem c3005tl_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tl.values = true := by
  decide +kernel
theorem c3005tr_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tr.values = true := by
  decide +kernel
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3005tl c3005tr (by decide +kernel) c3005tl_closed c3005tr_closed
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 11363353477
noncomputable def c3006tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26d380036bc0126000daf26d8beafaa00122fabea80ed8beafaa03b4e000daf0048806faa03b6201bea80ed380001800000000060004380001809b4e00006026d8806faa0
noncomputable def c3006tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20df57c569da37d5f15a76800379d000157ac804002000379d24da000de74049d5f56bc0000000c804ed3d5f56bc9b4e37d5af00498df56bc9b4f57d5af00000deb201
noncomputable def c3006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018861409980) c3006tll c3006tlr
noncomputable def c3006trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23eaf9ae000837a2338936d5e889e24da37a2279a76d5e889e000801be6b9a76800038e24da0000e38936d5f57c5000957d5f15a76d5f57c500080000e39a768de889e
noncomputable def c3006trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b4efabd0dc049beaf4379b4e01bd0dc049806f4373b4efabd0dc000006f5930000fabd64da76beaf3d669da01bcf58936806f3d624dafabcf58ed3806f437
noncomputable def c3006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 626952398) c3006trl c3006trr
noncomputable def c3006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 633119659973) c3006tl c3006tr
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2afa8df57d5e01bc0018000), (unpackWindows 7 3 5 0x24c936b4ed9b4e769c0020000), c3006t⟩
theorem c3006tll_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tll.values = true := by
  decide +kernel
theorem c3006tlr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tlr.values = true := by
  decide +kernel
theorem c3006tl_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018861409980) c3006tll c3006tlr (by decide +kernel) c3006tll_closed c3006tlr_closed
theorem c3006trl_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006trl.values = true := by
  decide +kernel
theorem c3006trr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006trr.values = true := by
  decide +kernel
theorem c3006tr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 626952398) c3006trl c3006trr (by decide +kernel) c3006trl_closed c3006trr_closed
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 633119659973) c3006tl c3006tr (by decide +kernel) c3006tl_closed c3006tr_closed
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 12643353477
noncomputable def c3007tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xed3c110aa03b4ef442a826d3bd10aa03b4f0abea80ed3beafaa09b4efabea826d3c2afaa03b4e8abea80ed3806faa09b4e01bea80ed380001800000000060004380001809b4e00006026d3a2afaa0
noncomputable def c3007tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b4f57d5af26d3d5f56bc9b4e37d5af0049c1156bc3b4e37d5af00498df56bc3b4f0455af26d3bd156bc0126f455af004980036bc3b4e000daf26d380036bc3b4ef455af26d3c1156bc
noncomputable def c3007tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2668182440608) c3007tlll c3007tllr
noncomputable def c3007tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc8040000deb2019b4e8822b00049d5e8ac03b4e8822b00049a208ac03b4f57a2b026d38de8ac0012637a2b00049a2156bc3b4e8855af26d3a2156bc3b4e37a2b026d3d5e8ac0
noncomputable def c3007tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x69da8855e74936a21579d69db57d5e75a768df579d24da37d5e74936d5f579d69db0455e75a76bd1579d24daf455e75a76800379d0000882c804002000379d24da000de74936c11579d
noncomputable def c3007tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90092033) c3007tlrl c3007tlrr
noncomputable def c3007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19820140220) c3007tll c3007tlr
noncomputable def c3007trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x69db57a0f58936d5e83d669da37a0f580023d109ae000904426b89368de83d60008fabe6b8002006f9ae00088abe6b9a76800038e00090455f34002000038e24da0000e3800242af9ae
noncomputable def c3007trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x24db0440f58000006f59324daf440f58936c2af3d669daf440f59a76c1103d624dafabcf58936a2af3d669dafabcf58936806f3d624da8820f59a76806f3d669da8abcf59a76c2af3d6
noncomputable def c3007trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1818551682006) c3007trll c3007trlr
noncomputable def c3007trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9b4e8abd0dc049a2af437012601bd0dced3806f4379b4e01bd0dced3a2af43769da882207da76d5e881f24db57a207da768de881f0000f44164c000411059324da37a207c936a20881f
noncomputable def c3007trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x957a213c002220884f012704410dced3c1104379b4f04410dc0020de884f9b4ef4410dc049c2af4373b4ef4410dced3c2af4379b4efabd0dc049beaf4379b4f0abd0dc049bd10437
noncomputable def c3007trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018912502839) c3007trrl c3007trrr
noncomputable def c3007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36369811) c3007trl c3007trr
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600922061) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x442b57d46fac1157a2b0441e8842af7d5e8abc037a208abd037a00018000), (unpackWindows 7 3 5 0x24c936b4ed9b4e769c0020000), c3007t⟩
theorem c3007tlll_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tlll.values = true := by
  decide +kernel
theorem c3007tllr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tllr.values = true := by
  decide +kernel
theorem c3007tll_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2668182440608) c3007tlll c3007tllr (by decide +kernel) c3007tlll_closed c3007tllr_closed
theorem c3007tlrl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tlrl.values = true := by
  decide +kernel
theorem c3007tlrr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tlrr.values = true := by
  decide +kernel
theorem c3007tlr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90092033) c3007tlrl c3007tlrr (by decide +kernel) c3007tlrl_closed c3007tlrr_closed
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19820140220) c3007tll c3007tlr (by decide +kernel) c3007tll_closed c3007tlr_closed
theorem c3007trll_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trll.values = true := by
  decide +kernel
theorem c3007trlr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trlr.values = true := by
  decide +kernel
theorem c3007trl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1818551682006) c3007trll c3007trlr (by decide +kernel) c3007trll_closed c3007trlr_closed
theorem c3007trrl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trrl.values = true := by
  decide +kernel
theorem c3007trrr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trrr.values = true := by
  decide +kernel
theorem c3007trr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018912502839) c3007trrl c3007trrr (by decide +kernel) c3007trrl_closed c3007trrr_closed
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36369811) c3007trl c3007trr (by decide +kernel) c3007trl_closed c3007trr_closed
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600922061) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 15203353477
noncomputable def c3008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdfc3f000c103f0430fc000c03030fc0c0f0fc
noncomputable def c3008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ff00fcc33ff3cffff03efc3f4003e3c0f803fe
noncomputable def c3008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3008tl c3008tr
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3008t⟩
theorem c3008tl_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tl.values = true := by
  decide +kernel
theorem c3008tr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tr.values = true := by
  decide +kernel
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3008tl c3008tr (by decide +kernel) c3008tl_closed c3008tr_closed
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 16483353477
noncomputable def c3009t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30cffcf03e3c3f4003e00ff800c103f07f030000c030300c3f000fd
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3009t⟩
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009t.values = true := by
  decide +kernel
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 19043353477
noncomputable def c3010tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf800fd3c3f7f0fd0c3f000c1000c03030fc0c00fc1
noncomputable def c3010tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fffc3fc33ff3cffff03f00ffbf03300fccf0ff
noncomputable def c3010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c3010tl c3010tr
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3010t⟩
theorem c3010tl_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010tl.values = true := by
  decide +kernel
theorem c3010tr_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010tr.values = true := by
  decide +kernel
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c3010tl c3010tr (by decide +kernel) c3010tl_closed c3010tr_closed
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 21603353477
noncomputable def c3011tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1003f7fffc0fff0fffc00304f0fcfc3f3f030000c030300c3f00ffc
noncomputable def c3011tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fffcff803f30cffc03fe0cff8f03efc3f4003efc0f8f3fe
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3011t⟩
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tl.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tr.values = true := by
  decide +kernel
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 22883353477
noncomputable def c3012tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b6637a5af26d980036bc012237a5af22d98de96bc9b4e000060004880036bc0000000060004380001808b4e00006022d980036bc
noncomputable def c3012tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x897a5f14916800379d6cda000de740020de97c5000037ac80400025eb2018b6697a5af26d9a5e96bc0000000c804002000379d
noncomputable def c3012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19501323964) c3012tll c3012tlr
noncomputable def c3012trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6cdaf4be698916806f9a66cda01be698916bd2f9a600080000e38916800038e6cda37a5f34916a5e97cd6cda97a5f35b36800038e
noncomputable def c3012trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26d9bd2f4b79b6601bd2dc048bd2f4b78b66f4bd2dc048806f4b70008f4be2b8000006f5930000f4bd64e2d9806f4b7
noncomputable def c3012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537327790) c3012trl c3012trr
noncomputable def c3012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 624529676237) c3012tl c3012tr
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1e97806f4bd237a40018000), (unpackWindows 7 3 5 0x136ce2d980916cda48b40020000), c3012t⟩
theorem c3012tll_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tll.values = true := by
  decide +kernel
theorem c3012tlr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tlr.values = true := by
  decide +kernel
theorem c3012tl_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19501323964) c3012tll c3012tlr (by decide +kernel) c3012tll_closed c3012tlr_closed
theorem c3012trl_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012trl.values = true := by
  decide +kernel
theorem c3012trr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012trr.values = true := by
  decide +kernel
theorem c3012tr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537327790) c3012trl c3012trr (by decide +kernel) c3012trl_closed c3012trr_closed
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 624529676237) c3012tl c3012tr (by decide +kernel) c3012tl_closed c3012tr_closed
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 25443353477
noncomputable def c3013tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12698a6b1275ba629ac4012637a6b1275b8de9ac4bd6e37a6b1004980036bc9d6e000daf26d38000180000000006000438000180bb4e0000602f5b80036bc
noncomputable def c3013tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x93a806fba6adea01bee98002000038e24da0000e3ab76800038e0008000de74936800379d0000000c8040000deb201000098ac806b76800379d
noncomputable def c3013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254417267396) c3013tll c3013tlr
noncomputable def c3013trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9d6e01bd2def5b806f4b70000f4c564c0004531593012601bd2dc0023d319ae000914c66bab7ac531ba6adeaf4c6e9893ac531ba6000801be6b8000006f593
noncomputable def c3013trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x93aa6298dfadea98a637ef5bc5314d724ea37a637eb7a8de98dfbd6ef4c535c049c5314d7000898a633c049bd314d79d6ef4c535e75bc5314d7
noncomputable def c3013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 551459023) c3013trl c3013trr
noncomputable def c3013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 634242931622) c3013tl c3013tr
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x114c5e98806f4c5237a40018000), (unpackWindows 9 3 5 0x5eb79d6f5bd493a8093adda49b40020000), c3013t⟩
theorem c3013tll_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tll.values = true := by
  decide +kernel
theorem c3013tlr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tlr.values = true := by
  decide +kernel
theorem c3013tl_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254417267396) c3013tll c3013tlr (by decide +kernel) c3013tll_closed c3013tlr_closed
theorem c3013trl_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013trl.values = true := by
  decide +kernel
theorem c3013trr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013trr.values = true := by
  decide +kernel
theorem c3013tr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 551459023) c3013trl c3013trr (by decide +kernel) c3013trl_closed c3013trr_closed
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 634242931622) c3013tl c3013tr (by decide +kernel) c3013tl_closed c3013tr_closed
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 24163353497
noncomputable def c3014tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fc3c3f3f0fc0cff3f03c000c030303c0f030fc
noncomputable def c3014tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f8003e0c3f8f0fd003040fc1003f7f0fd
noncomputable def c3014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c3014tll c3014tlr
noncomputable def c3014trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff83ffe3fffbf3fe00ff833fe3cff80ffe
noncomputable def c3014trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcf0ff00fccf03ffc0fff0ff
noncomputable def c3014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c3014trl c3014trr
noncomputable def c3014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c3014tl c3014tr
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3014t⟩
theorem c3014tll_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tll.values = true := by
  decide +kernel
theorem c3014tlr_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tlr.values = true := by
  decide +kernel
theorem c3014tl_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c3014tll c3014tlr (by decide +kernel) c3014tll_closed c3014tlr_closed
theorem c3014trl_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014trl.values = true := by
  decide +kernel
theorem c3014trr_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014trr.values = true := by
  decide +kernel
theorem c3014tr_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c3014trl c3014trr (by decide +kernel) c3014trl_closed c3014trr_closed
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c3014tl c3014tr (by decide +kernel) c3014tl_closed c3014tr_closed
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 1187513237
noncomputable def c3015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0fd0f0803e03303cc00c0c3000300c1
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3015t⟩
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  decide +kernel
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 1187513257
noncomputable def c3016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30ff43c200f80c100f40cc00c0c300f300fd
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3016t⟩
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016t.values = true := by
  decide +kernel
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 1187513277
noncomputable def c3017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c1cf30fccc3070cc3330c0c00c0c3003303cc
noncomputable def c3017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff30ffb3fe0fcf03e03f8fc20f0b3c200fb0fe
noncomputable def c3017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c3017tl c3017tr
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3017t⟩
theorem c3017tl_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tl.values = true := by
  decide +kernel
theorem c3017tr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tr.values = true := by
  decide +kernel
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c3017tl c3017tr (by decide +kernel) c3017tl_closed c3017tr_closed
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 1187513477
noncomputable def c3018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c1003f400c13cff3f3fc3c304f03cfc0f03030000c3c030cc0c003fc
noncomputable def c3018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f33fffbfffe00fcc30fefc3f8003efc0080fc2f00f83ffe
noncomputable def c3018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c3018tl c3018tr
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3018t⟩
theorem c3018tl_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018tl.values = true := by
  decide +kernel
theorem c3018tr_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018tr.values = true := by
  decide +kernel
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c3018tl c3018tr (by decide +kernel) c3018tl_closed c3018tr_closed
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 1187833237
noncomputable def c3019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cf30ccc0f30fcc033300c3030c3000c303000330cc
noncomputable def c3019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0f8fc200f83c203f70fdcf080fe
noncomputable def c3019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c3019tl c3019tr
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3019t⟩
theorem c3019tl_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tl.values = true := by
  decide +kernel
theorem c3019tr_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tr.values = true := by
  decide +kernel
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c3019tl c3019tr (by decide +kernel) c3019tl_closed c3019tr_closed
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 1187833257
noncomputable def c3020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f73fdc30703d03f4fccc004c0c00c0c3033300c1
noncomputable def c3020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3cff8cf30fcc0fec3f8fc20f0b3c200f83fe
noncomputable def c3020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3020tl c3020tr
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3020t⟩
theorem c3020tl_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tl.values = true := by
  decide +kernel
theorem c3020tr_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tr.values = true := by
  decide +kernel
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3020tl c3020tr (by decide +kernel) c3020tl_closed c3020tr_closed
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 1187833277
noncomputable def c3021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b0c103f70fd3330fcc00c0c3030300c1
noncomputable def c3021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcc3fecff83f3c0f80fecf08fc200fb0fe
noncomputable def c3021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3021tl c3021tr
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3021t⟩
theorem c3021tl_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tl.values = true := by
  decide +kernel
theorem c3021tr_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tr.values = true := by
  decide +kernel
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3021tl c3021tr (by decide +kernel) c3021tl_closed c3021tr_closed
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 3747993217
noncomputable def c3022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf00f80f30fcc0fd0ff40c100c0c3000f43c2
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3022t⟩
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022t.values = true := by
  decide +kernel
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 8867993217
noncomputable def c3023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0fcc0cf00f83fd0f0833e0304cf03fc033000c0c303cc00fd
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3023t⟩
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  decide +kernel
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 16547993217
noncomputable def c3024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0f0803e0fcc0fd33f40c100c0c3030f4ffd
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3024t⟩
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  decide +kernel
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 1188313217
noncomputable def c3025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e0fcc3c203f43fd00f8cf03fc033000c0c303cc00c1
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3025t⟩
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  decide +kernel
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 1189113237
noncomputable def c3026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c13f303cccf33fcc33300ccc33000c00c0c30c033ccc
noncomputable def c3026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccffefffb3f30ffbff200fb3f2c3f43f23fcb3fe
noncomputable def c3026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3026tl c3026tr
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3026t⟩
theorem c3026tl_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tl.values = true := by
  decide +kernel
theorem c3026tr_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tr.values = true := by
  decide +kernel
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3026tl c3026tr (by decide +kernel) c3026tl_closed c3026tr_closed
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 1189113257
noncomputable def c3027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f300fb3fd0fc83fe03f40c1c0f4ccc00c0c303f330fd
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3027t⟩
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027t.values = true := by
  decide +kernel
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 1189113277
noncomputable def c3028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320fc80fd03070c1c3f7ccc3f30c0c00c0c303333fcc
noncomputable def c3028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33ffbffecfcf0fe0ff803e3fcbff2c0fb3fe
noncomputable def c3028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3028tl c3028tr
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3028t⟩
theorem c3028tl_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028tl.values = true := by
  decide +kernel
theorem c3028tr_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028tr.values = true := by
  decide +kernel
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3028tl c3028tr (by decide +kernel) c3028tl_closed c3028tr_closed
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 8869273217
noncomputable def c3029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c33e0fcc3f20ff4ffd00f80fd3fc00c13cc003030c033033c0cfd
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3029t⟩
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  decide +kernel
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 10149273217
noncomputable def c3030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00f80f20fc83f333f4c3d03f430100c0c300304ffd
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3030t⟩
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030t.values = true := by
  decide +kernel
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 1189433237
noncomputable def c3031tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccf0300ccc33000c00c303030c300c
noncomputable def c3031tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c13307fcc0f333cc3f300c1
noncomputable def c3031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3031tll c3031tlr
noncomputable def c3031trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f803ec0f8ff2c3f43f2cfcbff2
noncomputable def c3031trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfffe0ffb3fe3ff83f3
noncomputable def c3031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3031trl c3031trr
noncomputable def c3031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3031tl c3031tr
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3031t⟩
theorem c3031tll_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tll.values = true := by
  decide +kernel
theorem c3031tlr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tlr.values = true := by
  decide +kernel
theorem c3031tl_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3031tll c3031tlr (by decide +kernel) c3031tll_closed c3031tlr_closed
theorem c3031trl_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031trl.values = true := by
  decide +kernel
theorem c3031trr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031trr.values = true := by
  decide +kernel
theorem c3031tr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3031trl c3031trr (by decide +kernel) c3031trl_closed c3031trr_closed
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3031tl c3031tr (by decide +kernel) c3031tl_closed c3031tr_closed
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 1189433257
noncomputable def c3032tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004fccff30ccc00c0c30f033ccc
noncomputable def c3032tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803230cb0fdc30703d03f73fd
noncomputable def c3032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3032tll c3032tlr
noncomputable def c3032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3fff8cf30fcf3fef3f83fe00fb3f23fcbff233f8ffe
noncomputable def c3032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3032tl c3032tr
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3032t⟩
theorem c3032tll_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tll.values = true := by
  decide +kernel
theorem c3032tlr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tlr.values = true := by
  decide +kernel
theorem c3032tl_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3032tll c3032tlr (by decide +kernel) c3032tll_closed c3032tlr_closed
theorem c3032tr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tr.values = true := by
  decide +kernel
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3032tl c3032tr (by decide +kernel) c3032tl_closed c3032tr_closed
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 1189433277
noncomputable def c3033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8c32f0cb0fdc3040fdc0cbfccf330fccf03003030c0c0c33300c1
noncomputable def c3033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3fffb3fe3ff83f3f3fb0fe33f803e3fcbff2c0f83fe
noncomputable def c3033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3033tl c3033tr
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3033t⟩
theorem c3033tl_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033tl.values = true := by
  decide +kernel
theorem c3033tr_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033tr.values = true := by
  decide +kernel
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3033tl c3033tr (by decide +kernel) c3033tl_closed c3033tr_closed
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 1189433337
noncomputable def c3034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c33c0ff000c0c303cc000c
noncomputable def c3034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc33e33f8ffe0ff43f2ff300c103f403e
noncomputable def c3034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3034tl c3034tr
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3034t⟩
theorem c3034tl_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tl.values = true := by
  decide +kernel
theorem c3034tr_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tr.values = true := by
  decide +kernel
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3034tl c3034tr (by decide +kernel) c3034tl_closed c3034tr_closed
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 1189433537
noncomputable def c3035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c0c300fc00fc
noncomputable def c3035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe0ff8ffe0fc803e03043c103f40fe
noncomputable def c3035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3035tl c3035tr
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3035t⟩
theorem c3035tl_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tl.values = true := by
  decide +kernel
theorem c3035tr_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tr.values = true := by
  decide +kernel
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3035tl c3035tr (by decide +kernel) c3035tl_closed c3035tr_closed
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 1189433577
noncomputable def c3036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30fc803e33fbffc0307c3c00c0c30f3f00fd
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3036t⟩
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  decide +kernel
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 16549593217
noncomputable def c3037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc803e0fcc0fdf3f40c100c0c30f0f7ffd
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3037t⟩
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  decide +kernel
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 1189913237
noncomputable def c3038tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c3fc000cc0303f000c303030c33f0
noncomputable def c3038tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3073ccc330ccc0f30fcc
noncomputable def c3038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3038tll c3038tlr
noncomputable def c3038trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2cff43f2cfcb0fdcf04fc103f43fd
noncomputable def c3038trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3fec0f80fec3fb3fe
noncomputable def c3038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3038trl c3038trr
noncomputable def c3038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3038tl c3038tr
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3038t⟩
theorem c3038tll_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tll.values = true := by
  decide +kernel
theorem c3038tlr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tlr.values = true := by
  decide +kernel
theorem c3038tl_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3038tll c3038tlr (by decide +kernel) c3038tll_closed c3038tlr_closed
theorem c3038trl_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038trl.values = true := by
  decide +kernel
theorem c3038trr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038trr.values = true := by
  decide +kernel
theorem c3038tr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3038trl c3038trr (by decide +kernel) c3038trl_closed c3038trr_closed
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3038tl c3038tr (by decide +kernel) c3038tl_closed c3038tr_closed
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 1189913257
noncomputable def c3039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccccfc0ff030330f000c0c3003c03f0
noncomputable def c3039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c1cf30fccc0070c1
noncomputable def c3039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3039tll c3039tlr
noncomputable def c3039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcb3fd03f70fd0ff4032
noncomputable def c3039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3fe03fb0fe0ff8cf3
noncomputable def c3039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3039trl c3039trr
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3039t⟩
theorem c3039tll_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tll.values = true := by
  decide +kernel
theorem c3039tlr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tlr.values = true := by
  decide +kernel
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3039tll c3039tlr (by decide +kernel) c3039tll_closed c3039tlr_closed
theorem c3039trl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039trl.values = true := by
  decide +kernel
theorem c3039trr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039trr.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3039trl c3039trr (by decide +kernel) c3039trl_closed c3039trr_closed
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 1189913277
noncomputable def c3040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f043c1cf040c1cf30fccc304ccc3fc0c0c0fc003030c0cf0cfc03cc
noncomputable def c3040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcc3fe03fb0fecff803ecfc8ff2c0cb0fd0ff73fd0fcb03e
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3040t⟩
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tl.values = true := by
  decide +kernel
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tr.values = true := by
  decide +kernel
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 1190073237
noncomputable def c3041tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc330c0c033000c00c303030c300c
noncomputable def c3041tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04cc10f040c10f333cc3f330c1
noncomputable def c3041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3041tll c3041tlr
noncomputable def c3041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcc3fe03fb0fecff803ecfc8ff2cff40fdc3f43fd0fcb03e
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3041t⟩
theorem c3041tll_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tll.values = true := by
  decide +kernel
theorem c3041tlr_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tlr.values = true := by
  decide +kernel
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3041tll c3041tlr (by decide +kernel) c3041tll_closed c3041tlr_closed
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tr.values = true := by
  decide +kernel
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 1190073257
noncomputable def c3042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd3f043c1cf0703d0304fccc004c0c00c0c3033330c1
noncomputable def c3042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc3fecff83f303f8ff200f83f2cff4032cfcb0fe
noncomputable def c3042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3042tl c3042tr
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3042t⟩
theorem c3042tl_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tl.values = true := by
  decide +kernel
theorem c3042tr_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tr.values = true := by
  decide +kernel
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3042tl c3042tr (by decide +kernel) c3042tl_closed c3042tr_closed
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 1190073277
noncomputable def c3043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43fd3f043c1cf040fdc304fcc0304c0c00c0c303330cc1
noncomputable def c3043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcf3fec3f83fe0fcc03ec0fb3f2c0c83f23fc80fe
noncomputable def c3043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3043tl c3043tr
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3043t⟩
theorem c3043tl_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tl.values = true := by
  decide +kernel
theorem c3043tr_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tr.values = true := by
  decide +kernel
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3043tl c3043tr (by decide +kernel) c3043tl_closed c3043tr_closed
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
