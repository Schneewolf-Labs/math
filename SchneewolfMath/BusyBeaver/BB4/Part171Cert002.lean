import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part171
noncomputable def c378M : Machine 4 := unpackMachine4 20947365397
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf10c30f0c00c70f0003333000c303003c0c0c
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fff0e333bcce303bc0e3fc4c023c08f0e
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 22227365397
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f3008c0ef03803103c400c00c30303030cf1
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 23507365397
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fcc0e30080c2f03803103c400c00c30303030cf1
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 468973397
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc033334c32303803103c400c00c3c30c03000d
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 468989397
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e000c00e3334c32c03803103c7c3000c0c3000300cd
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 469013397
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0e3c38c323334fcd3cc8031003030cf3c0030f0c3f30ffc00f1
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 469021397
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0e3c38c323334fcd3cc80f10030031f3c0030f0c3f30ffc030d
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 469029397
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30e3c38f323f34c3230380f10030031f3c0030f0c3f30ffc0ccd
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 469093397
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc400c0f33cf000c3c30fcc3ff0
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0e000cf3233f4ffd30c8c0e
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 469101397
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc430c00c40f1f3c3ff000c3c30fcc000c
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c38cce3f38f320ff4ffd30c8c0e
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 469109397
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7ff00033f3000c3c300cc3cf0
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0e0f38f3233f4ffd30c8c0e
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 469493397
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c8c0e000c0f100c000c00c4c0d
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 469509397
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c00e303800303c4c0d00c000c00c4c32
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 469573397
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30c303fc0c0033038f0ef00cc3230f4f3d00c403000300cc03c4f32
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 469581397
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0fc4c3d3cf403100c000c0c300f1
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0ccce3cc8c0e3c38003
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 469589397
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0c0ce3038f0e000cc3230f4f3d00c40300cc000c03c4f32
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 723581397
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c700c00c70313cc3f3000c0c30f0c000c
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c400dc037f310cc73313cc40f1
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c394tll c394tlr
noncomputable def c394trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008ccdf334c02fc340cd0c3730d3c370cd
noncomputable def c394trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330ccc0efc08cc2f308f0e
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394trl.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394trr.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 723741397
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc2c038c0e0cc40f100c0c3000300cd
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 725181397
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccf23038c32f0340cdf0c800d0cc40f100c403030c000cf0c4c0d
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 723589397
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc30230380f100c0c3000300cd
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 3283357397
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0e00cc3f333300f100c0c3000300fd
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 8467365397
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc0ef008c0e00cccf130c40f13030030c0c000cf033cf1
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 11027365397
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf130c40f133c4c0c00c30300033c0c
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc0ef00800e3038033
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 21267365397
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ccc3300c3033c0c03c30f000c3030ccc000c
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f31fcc40f1f330c31fc300cc3333c31
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e3338c0ef038f0ef00bf020fc4ff1ffc7cc2
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f0ccc03f00ccc33f0ccc3f
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 23827365397
noncomputable def c402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c003300c303333000c30300cc30f0
noncomputable def c402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc7f3103c4c31cc30f0cfc33c31
noncomputable def c402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c402tll c402tlr
noncomputable def c402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ef308c0ef03bf023fc7ff1f0080c2
noncomputable def c402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cc03f30fc0330338ccef338c33
noncomputable def c402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c402trl c402trr
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c402t⟩
theorem c402tll_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tll.values = true := by
  decide +kernel
theorem c402tlr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tlr.values = true := by
  decide +kernel
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c402tll c402tlr (by decide +kernel) c402tll_closed c402tlr_closed
theorem c402trl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402trl.values = true := by
  decide +kernel
theorem c402trr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402trr.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c402trl c402trr (by decide +kernel) c402trl_closed c402trr_closed
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 4628165397
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc02303803330c40f100c000c3030002
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 8468165397
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff008c0e00ccc3100c000c30300f1
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 9748165397
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc02f008c0e00c4c3100c000c30300f1
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 11028165397
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc02303803330c40f100c000c3030002
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 21268165397
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13c30c313cc4c0c00c00f0003030c
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccce00ccc0ef00bf02f308f0e
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 22548165397
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff008c0e00ccc3100c000c30300f1
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 23828165397
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0e00cfcc2fc080c230380f130c4f3130300300cc000c3c33c02
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 788373397
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0230380f100c000c30c4c0d
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 788389397
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00800e30380f100c000c30c4c0d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 788461397
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f10fc4c3100c000c0c30f31
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf0e333bcc203f7c02fc08c0e
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 788469397
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333c380cef30bc02fc08c0e30f4f3103c400c00c033030c4f3d
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 788485397
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f008c0e30c403000300f1
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 8468645397
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0e00cc0f100c000c30c7c02
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 11028645397
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0038c0e00cc0f100c000c30c7c02
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 21268645397
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7c023cc40f133c430c033000c00c00f03030c31
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0330ccc03f3c3bf0ef308c0ef038cce
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 23828645397
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00ccc3f3c3bcc230380cef008f3103c400c00c033030c7f02
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 788989397
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3038033003bccdf0cb00e0334c3103c7c3000c0c300030ccd
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 789021397
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c31003c400310c0c40c313ffc3fff0ff3c0f3f0fcfc0000c
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cd0ff343ccd3f33433cd0fc3430cd00c34330d03c34f0cd
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0e000cc3f323fcc8300e3f0c833320c0c8f0320f0c8f332
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 789029397
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30310f0c4000cfcfc3fff003033ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e000cc3c0e3fcc8300e0cc38f0323f0c8f3cd3c334fccd3ff34f332
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 4629765397
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0c8c313cc40f10c30ccc00c03f00030fcc
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccce3f38033ffc8c0e03cbcf20fc8f0e
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 8469765397
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c38033ffcbf32f3c8c0e03c4c313cc4ccc00c000c3f33c32
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 9749765397
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc4c3203c4c313cc4cf13f300cc3330c0c00c000c3c30031
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f00cfcceff383333c38c0ef03bcf23ccbf32ffcbf0e
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 11029765397
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4c313cc40f10c30ccc00c00f00030fcc
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccce3f38033ffc8c0ef0cbf32f3c8f0e
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 21269765397
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4c313cc40f10c30ccc00c00f00030fcc
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3338fce00ccc0efccbcf2ffc8f0e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 22549765397
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c38033ffcbf32f3c8c0e03c4c313cc4ccc00c000c3f33c32
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 23829765397
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4c313cc40f10c30ccc00c03f00030fcc
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccce3f38033ffc8c0efcc80f2f3c8f0e
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 789949397
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038033f0c800ec0380f1033400c00c0c3030c4ccd
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 789973397
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0ef3cbc32fccbff23334f3103c430c00c000c30c4fcd
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 789989397
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330c38f0effcbf32f3c8c0e3f340f13334c3100c000c3cc7c32
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 790061397
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f133f4c3100c000c0c30f31
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c38cce3f3bff2f0cbf32f3c8c0e
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 790069397
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf0e0f3bff2fccbcf23038ffd03c4cfd30c40300cc000c3cc7c32
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 790085397
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333338fce303bcf2ffc8f0ef0c8f3103c430c00c000c30c7f32
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 8470245397
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf00ccccf303bcf2ffc8f0ef0c8f3103c430c00c000c30c7f32
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 11030245397
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf00ccccf0c3bff23038f0efcc80f1f0c8c3100c000c3cc7cf2
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 21270245397
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f323fc7c3233c4f3103c43f10f3030c3c3000c00c00f03030c31
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ccffce00cc03ff33bf0e333bc0effc8c0e3c38fce
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 23830245397
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc03333fcf0effc8c0e0f3bf3203c7c3230c40300cc000c3cc7cf2
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 8531365397
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc02303bc0e30300f100c30300030cf1
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 9811365397
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f3008c0ef03803103c400c00c30303030cf1
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 11091365397
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f3008c0ef0380f133c400c00c30303030002
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 21331365397
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4c0c0c30f0c03c30f000c3030ccc000c
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fff0e333bcce303bc0e3fc4c023c08f0e
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 22611365397
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc02303bc0e30300f100c30300030cf1
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 23891365397
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f0308c0ef0380f133c400c00c30303030c02
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 852989397
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303803330c800ec0380f10337c3000c0c300030ccd
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 853013397
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0e30c8ccd3f34f320c33ff00033f3000c3c30f3c00f1
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 853021397
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0e3c38c323334fcd3cc80f10030031f3c0030f0c3f30ffc030d
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 853029397
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330c38f0e3cc8fcd30c8c0e03c7ff00033f3000c3c30f3c0ccd
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 853101397
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1003030c03c7cf000c3c30fcc3ff0
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c38cce3f38f320ff4ffd30c8c0e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 853109397
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf0e0f38f323ff4c3230380f1ffc000cfcc0030f0c0330f3c0cfd
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 1171637397
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccf3333cc03303383ce30ccc0e0cf40c203c40300cc000c00f4f0e
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 19091845397
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcff300fcf3300ccc3333cc0ce3038f0e03c40300cc000c03083ce
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 1173237397
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc0333338fcef0ccc0e3cf40f203c4030003030c30f4f0e
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 2453445397
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f303bc0e00cc0f133c400c00c303030300f2
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 3733445397
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050e000aecc143807b660a6b90001980ca0407b000a6b90000a724e0807b013073401ed9ac1cd0000000a714000000006000003b3018000019829c500000003281
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe983b36c003d60ecdb000e053ac9c003c14eb27b3670766b0ecd980004830000053920cf66800984e3d9a00026a8f66bb309aa3d9aecd6138000414e483
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69048350) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x41d9766aecc33580130ac1c983a0a7014ecc1400280048000), (unpackWindows 4 3 5 0x1ec7b340038000), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69048350) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 16533445397
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f032003cbf3310ccc4f331003c7f30c3c0c4330c000c0000c3cc33f031
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0fffc3ffc0fc0c3f0f0fc0033fc0ccf0cefc3c8300efc338303f
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 17813445397
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0cfc33c0c00c000c303030c
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bff230380f2f0c8f32fccbcf2
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc033f0ccfcefc38ccef33bfce
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3fffcc03f30fcf3f
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 19093445397
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fff3300cfc33f3cccce3038f0e03c4030003030c03c8fce
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 1043861437
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b03303343cd300803103c4cf000c0c3000f000d
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1173461437
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333bc3330c80cd0f34c0e03c433c00c4cf000c0c3000f000d
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 2582117437
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40c3c000c43330000c0303000cc0003c
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c00ce0003c300e003340ccd0c0c8330e
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 1299901437
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fcc2303b0cdc3c40cd330bf31ccc4f31c0f003030c003c0cc40f1
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 7699901437
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0334cc2303833100c0c3000f00f1
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 14099901437
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcc2303b0cdc3c40cd330bf31ccc4f31c0f003030c003c0cc40f1
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 20499901437
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f083cd3308c0e03c403c0cc4cf000c0c303fc00cd
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 23059901437
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0334cc2303833100c0c3000f00f1
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 10261501437
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0334cf2303833100c0c3000f00f1
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 23061501437
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0cf033103c4ff000c0c3033c003c
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccce33c8ff23038fce
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 147909437
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f100340cdc0f003100c0c3000f00f1
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c003c00c0c3cc08f02c008c020c08c0e
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 211909437
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c0800e30380f100c0c3000f00cd
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 787909437
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3020038c0e03c4c0d00c0c3000f00cd
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 851909437
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230380f100c0c3000f00cd
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 149509437
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1c0340cdc0f303100c0c3000f00f1
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3303bc03330cf32f0c8332cccbf32
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 213509437
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ccb00e30380f100c0c3000f00cd
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 789509437
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3033433230380f100c0c3000f3c0d
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 853509437
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c403c30f0f3000c0c30f0c3f30
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf0efc3bc0e3334332303830e
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 86309437
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380c30cc80cd0f34c0e0cf0ff000f0f3000c0c3033c00f1
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 726309437
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c3ff000f0f3000c0c30f0c3f30
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3303830e3c38fcd03c40cd3334332
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 147277437
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3030334c0e00f003030c00f1
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 211437437
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c230380f100c0c3000f00cd
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 211597437
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400dc0f003100c0c3000f3031
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0030c0f303c308c0e0008c020308003
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 213357437
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f230380f100c0c3000f00cd
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 467597437
noncomputable def c483tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031000f0c03c000c43c30000c03030cc0c33c30
noncomputable def c483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33034c00d03034c0f1330c4c331003c4000d
noncomputable def c483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c483tll c483tlr
noncomputable def c483trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e0cc0b3302cc3083c02303343002cc00b3c02
noncomputable def c483trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c03030cc0c30030f03b3c0e0000f3003
noncomputable def c483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c483trl c483trr
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c483t⟩
theorem c483tll_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tll.values = true := by
  decide +kernel
theorem c483tlr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tlr.values = true := by
  decide +kernel
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c483tll c483tlr (by decide +kernel) c483tll_closed c483tlr_closed
theorem c483trl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483trl.values = true := by
  decide +kernel
theorem c483trr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483trr.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c483trl c483trr (by decide +kernel) c483trl_closed c483trr_closed
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 531597437
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300300c0c000e0300830c20c03800f130034003c000c0303000cc400cd
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 2067277437
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf00f130f3ff000f033c0fc0cf0f3c3c3000c0c3003c0ff0
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3f38ccef33bfce30383cd3f340cd0fc4ff13337c0e
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 3347277437
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cc0e0334ccdf038c3c03c7c3000c0c3000f0cf1
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 8467277437
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c403c30f0f3000c0c30f0c3f30
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0e0ccfc0e0334ccd3038f0e
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 14867277437
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c03c7ff000f0c3c33c3cf000c0c30f0c0ff0
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cffc0ef33bfce0f34fcd3fc40cd3334c0e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 16147277437
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfcc0e0334ccdf038c3c03c7c3000c0c3000f0cf1
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 21267277437
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c4f3c03c4c3cffc003c0cf3cf003c0cf03cc003030c3c30fcc0ff0
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fff38333f33bf0e3338fcef038fcd3038ccd3fc40cd0f34f0e
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 22547277437
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c403c30f0f3000c0c30f0c3f30
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0e0ccfc0e0334ccd3038f0e
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 25107277437
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034c3c03c4cf13cc3f3000c0c30f0c003c
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33303cc03ff038f0e0334ccd303bf0e
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 851437437
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf333038cc2f30833303340f1c3c403c00c0c30c0f30cd
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 851597437
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1c0340cdc0f303100c0c3000f00f1
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf333038c33f008cc2f30bc33
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 851757437
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333330b00e30380f100c0c3000f00cd
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 11155277437
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303833333cc0f100c0c3000f00cd
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 23955277437
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0cf00f10334ff000c0c3033c003c
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf33338fce0cccff3
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 1171437437
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3833303080cd0f34c0e0cf0ff000f0f3000c0c3033c00f1
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 1043941437
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f7cf000c0c3033c003c
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc023038ffd33f7cfd0ff7ffd
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 10260741437
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0f3c3103c403c00c0c30f0c0c3c
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303bc0e303fc0203f4cfdf3f400e
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 23060741437
noncomputable def c501tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f0cf0f3c003c0cc0f3000c0c30f0c3f30
noncomputable def c501tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf7cf130f7c3df0c7f310cf0f3cfcf00f1
noncomputable def c501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c501tll c501tlr
noncomputable def c501trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bc02fc0bcc20ff4ffd03f4cfdf3f7ffd
noncomputable def c501trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfccce3c3bf0e033bcce
noncomputable def c501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c501trl c501trr
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c501t⟩
theorem c501tll_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tll.values = true := by
  decide +kernel
theorem c501tlr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tlr.values = true := by
  decide +kernel
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c501tll c501tlr (by decide +kernel) c501tll_closed c501tlr_closed
theorem c501trl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501trl.values = true := by
  decide +kernel
theorem c501trr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501trr.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c501trl c501trr (by decide +kernel) c501trl_closed c501trr_closed
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 1173541437
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f4f3cfcf3c31f3c003c00c0c3033c033c
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0cfc323038cce0ff4ffd03f4cfdf3f7ffd
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 10262341437
noncomputable def c503tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff000f0c3c3cc3f3000c0c30f0c3cf0
noncomputable def c503tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dffc4c3df0f40f1fcf3c31fcc7cf1
noncomputable def c503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c503tll c503tlr
noncomputable def c503trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bf32f3cbff23ff7ffd03f4cfdf3f7c32
noncomputable def c503trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fcce0c38f0efc3bfce
noncomputable def c503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c503trl c503trr
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c503t⟩
theorem c503tll_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tll.values = true := by
  decide +kernel
theorem c503tlr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tlr.values = true := by
  decide +kernel
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c503tll c503tlr (by decide +kernel) c503tll_closed c503tlr_closed
theorem c503trl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503trl.values = true := by
  decide +kernel
theorem c503trr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503trr.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c503trl c503trr (by decide +kernel) c503trl_closed c503trr_closed
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 23062341437
noncomputable def c504tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c504tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f40f1f3c7ff1fcf3c31f0f033c3cf3f31
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c504tll c504tlr
noncomputable def c504trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2ffcbffdf0cbf32f3f43fdfcf40fd33f4ffd
noncomputable def c504trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffffce33ffcfff3383cef038f0efc38fce
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c504t⟩
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tll.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tlr.values = true := by
  decide +kernel
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504trl.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504trr.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 2582197437
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1003f4c03c300c400f10ccc33330000c03030cc0c0003c
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f0c03b300e033f4ccfdcc0c8c0ce
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 24467317437
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30383c330fc0f100c0c3000f00fd
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 25107317437
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038cfd3ff40f100c0c3000f00fd
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 3859989437
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0800e30380f100c0c3000f00fd
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 15379989437
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3380ff30380fd0f08f0e30f403c03c433000c0c303cc0f3d
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 16659989437
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230380f100c0c3000f00fd
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 148789437
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033338fce0f080fd0ff4c0e03c403c0cf0cf000c0c303fc03f1
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 788789437
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c4c3cffc003c3cf0f30fcc3c3000c0c300cc3cf0
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff38333fc3bcce0f38c0ef038ffd03f4cfd0f08f0e
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 3861589437
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb00e30380f100c0c3000f00fd
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 15381589437
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0cf00f1f0f4ff000c0c3033c003c
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcfce33fcc0e0ff7ffd0fc8cce
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 16661589437
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf00f1ffc003c30f0f30fcc3c3000c0c300cc3cf0
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3383ceff3bc0e3c383f233f4ffd303bf0e
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 86389437
noncomputable def c516tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fcc0cf0f3c033000c0c30f0c0f30
noncomputable def c516tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c516tll c516tlr
noncomputable def c516trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40f10ff0ffcfff00fd
noncomputable def c516trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff38f0efff43f230383ce
noncomputable def c516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c516trl c516trr
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c516t⟩
theorem c516tll_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tll.values = true := by
  decide +kernel
theorem c516tlr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tlr.values = true := by
  decide +kernel
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c516tll c516tlr (by decide +kernel) c516tll_closed c516tlr_closed
theorem c516trl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516trl.values = true := by
  decide +kernel
theorem c516trr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516trr.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c516trl c516trr (by decide +kernel) c516trl_closed c516trr_closed
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 726389437
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f0f3cfcf3c3cffc003c0cf3cf0fcc0cf00cc003030c3c303cc0ff0
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfceff38f0e0fc8c0e0f38ffdf3f43fd03f4ffcfff00f133f7ffd
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 4115357437
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0038c0e0f0c0f100c0c3000f00fd
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 15635357437
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f4c0e0f0c0f100c0c3000f0c3d
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 16915357437
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e0f0c0f100c0c3000f00fd
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 467677437
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703d0cf733d00f033100c0c303cc00f1
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0cc0ecff4cc23f08f0e
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 467837437
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f0cecf3b30ec038c0e3c38cc203c40fd00f003030c0f300cc4fc2
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 531677437
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33338fce0c080fd0ff4c0e03c403c0cf0cf000c0c303fc03f1
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 10963357437
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3c3fcf0003cfcfc3fff03c0f03c30ff0c3f030000c03030030c3ff30
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0f0380f0e00fccfcfd3fff400fd0f3f000f13c3f4300e
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 23763357437
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcf030fc000f0f03c030f03f30fcfc3f030000c0303003cc3fff0
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff0fc380fce00fcc0cfd3fff400fd003c40cf13c3f4300e
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 12307357437
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3c3cf00f1f3c3ff000c0c30f0c003c
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffce0ccc3f3303bc0e03f4cfd3ff7cce
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 4755357437
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc038c0e0fcc0f100c0c3000f00fd
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 16275357437
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03f4c0e0fcc0f100c0c3000f3c3d
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 17555357437
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf103f433c00f0c3c3cf3cf03fc3c3000c0c3033c3ff0
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfffff383f333fcccef338c0e0ff4ffdf038fce
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 403893457
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30313c0c4f33c00cf0333cfccf0303c3c0f3f030000c0f030000f3f03c
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00ef000c300e3c00bf0023c03830cd3c334f0f1003c430f1fc3c7f0cd
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 403909457
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd0f33430310f0c400f13f0c0f330000c0f030030c0003c
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf330fcc03f0c0fc0c30f038030e3f008f3020c03bc003
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 403973457
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c3cf0f03f000c0c30f0c003c
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c7ffcfcf03fc3ff0c31
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c532tll c532tlr
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cfceff38cce303bc0ef33bffdf3f4ffd03f43f13fc7ff133f7c02
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 403981457
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f133c7cf1f0c7f3c30c40f10cf0c3cf0f3c3000c0c3000f0f3c
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033f3bfce3338c0ef03bccefff43fd3ff4cfdffc40fdf3f7c02
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 8275845457
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300cc0ec00fc0303c4c31f0c4c3c00c003cf0f3c02
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 10835845457
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0c40f1000bc3c00c003c30f0c31
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303f003303bc0e000cc03
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 23635845457
noncomputable def c536tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf0c3130f3c3c00c033000f033c
noncomputable def c536tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2fc080c2330bcf1fcc40f133c7c02
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c536tll c536tlr
noncomputable def c536trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f33b003300c0cef038f0efc38cce
noncomputable def c536trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f30ffc3f0cfc03f3c0ff03c30f03f
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tll.values = true := by
  decide +kernel
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tlr.values = true := by
  decide +kernel
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trl.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trr.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 723909457
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337c3103c70f1c0f0c3c00c0c3000f0c31
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303ccf02f008302cc0bf02
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 723973457
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c0cf003cc0f0c3ccfc0ff000c0c300fc3ff0
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f1cff0ffc3cf3f3c0ff3ffc
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c538tll c538tlr
noncomputable def c538trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd3fc7ff1f3c43f1cfc40fd
noncomputable def c538trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcce3f3bfce303bc0e3ff7ffdf008cce
noncomputable def c538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c538trl c538trr
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538trl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538trl.values = true := by
  decide +kernel
theorem c538trr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538trr.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c538trl c538trr (by decide +kernel) c538trl_closed c538trr_closed
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 723981457
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f130c4f3cfcf3c310cf0c3cf0f003c00c0c30c0f333c
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec0cfc0ef008c0e333bff103f73f1f3c43f13fc70fd
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 1043853457
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c31f0f00fcc3f003cc0f0cf000c3030f3c0c3c
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b033ff37c0230383cdcf37cf1c3c4cf13034fcd
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 1043861457
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34c3103c70f100f303c00c0cf0f3c0031
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033300bc023038fcdc3343cdcf37fcd
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 1043869457
noncomputable def c542tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0fcf03cfc03f30000c00c300ccc0f0f0
noncomputable def c542tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0083fcd3c0080ccd0c0c43c31003c433cd
noncomputable def c542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c542tll c542tlr
noncomputable def c542trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f38c0ce33338030e3fc08300e0f0380f0e
noncomputable def c542trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcfccf3f0fcfcf33f00cfcc33f0ccfc0f3
noncomputable def c542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c542trl c542trr
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c542t⟩
theorem c542tll_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tll.values = true := by
  decide +kernel
theorem c542tlr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tlr.values = true := by
  decide +kernel
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c542tll c542tlr (by decide +kernel) c542tll_closed c542tlr_closed
theorem c542trl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542trl.values = true := by
  decide +kernel
theorem c542trr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542trr.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c542trl c542trr (by decide +kernel) c542trl_closed c542trr_closed
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 1043893457
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f031ffcf030310fcf3f33c03cf0ff3c0ccf0f03cfc0f3f0f0000c0f0f0000f0f33c
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0333c33bf0ce0c038f002fc00bf00e3cf37f3f10cf3433f13c3c7f0f13cfc7f3cd
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 1043909457
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd0ff3430310f0c400f13f3c0fff0000c00c303c3c0003c
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fcfcc33f3ccfc3f30f0380f0e3f008ff020c03bc033
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 1043933457
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4cfcf3f0c31f3c003c00c3c3033c3c3c
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c0230383fdf0f4cfdf3f4ffd
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 1043941457
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc023038ffdf3f43fdfff7c3df0c40f100f003033c3cf030c4cfd
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 1043949457
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c433c3cf3f3c00f0c3c00c0cf0f3c3c3c
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec0ccc0ef038cce3ff7ffd33c7cf10ff7c02
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 1043973457
noncomputable def c548tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c3cf0f03f000c0cf0f3c003c
noncomputable def c548tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c7ffcfcf03fc3ff0c31
noncomputable def c548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c548tll c548tlr
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccfceff38cce303bc0ef33bffd0ff4ffd33f43f13fc7ff1f3f7c02
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c548t⟩
theorem c548tll_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tll.values = true := by
  decide +kernel
theorem c548tlr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tlr.values = true := by
  decide +kernel
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c548tll c548tlr (by decide +kernel) c548tll_closed c548tlr_closed
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 1043981457
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf1f0c7f3c30c40f10cf0c3cf0f3cf000c0cf000f0f3c
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcec0cfccef038cce3f3bffdf0083fd3fc7ff13ff4c0e
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 12691845457
noncomputable def c550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc310cf0f3cfcf0c3c00c033000f3c3c
noncomputable def c550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2f00bf023308cf13cc7f3103c7cf1
noncomputable def c550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c550tll c550tlr
noncomputable def c550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330338ccef338f0eff08c0ef03bf0e
noncomputable def c550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00fcc3ff33f0cf3333ccf0f3
noncomputable def c550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c550trl c550trr
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c550t⟩
theorem c550tll_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tll.values = true := by
  decide +kernel
theorem c550tlr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tlr.values = true := by
  decide +kernel
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c550tll c550tlr (by decide +kernel) c550tll_closed c550tlr_closed
theorem c550trl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trl.values = true := by
  decide +kernel
theorem c550trr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trr.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c550trl c550trr (by decide +kernel) c550trl_closed c550trr_closed
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 25491845457
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf0c3130f3c3c00c033000f033c
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30bc02fc08cc2f3c4ff1fcc40f133c7ff1
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c551tll c551tlr
noncomputable def c551trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3ce3f3bfce3c3bf0eff08c0ef03bcce
noncomputable def c551trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcfccff3c3cccf3f3cfff3
noncomputable def c551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c551trl c551trr
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551trl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trl.values = true := by
  decide +kernel
theorem c551trr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trr.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c551trl c551trr (by decide +kernel) c551trl_closed c551trr_closed
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 8915845457
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f1fc0c400f1ffcf03f3c3fcf03031fccf0333c3ccf0f03c000c0003cfc0f00f3c
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cf0cf3cf3cf3c3cff0cef00cff0f3fc03bf0020c03bf3f10cfc4f3f13c008f0ce
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 11475845457
noncomputable def c553tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4f31fcc7c3c00c003c30f0c31
noncomputable def c553tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3bfc2303bf02f0083023c0bcc2
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c553tll c553tlr
noncomputable def c553trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f333cfcf30fcc0f3fc3b033cccf0f3
noncomputable def c553trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfffcf00fcc3c3cf
noncomputable def c553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c553trl c553trr
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c553t⟩
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tll.values = true := by
  decide +kernel
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tlr.values = true := by
  decide +kernel
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553trl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553trl.values = true := by
  decide +kernel
theorem c553trr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553trr.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c553trl c553trr (by decide +kernel) c553trl_closed c553trr_closed
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 24275845457
noncomputable def c554tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f31fcf0c31f0c7c3c0cf003c00c033030f0f3c
noncomputable def c554tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc2ff08cc2f3083c2ffc7c0233c7cf13fc7f02
noncomputable def c554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c554tll c554tlr
noncomputable def c554trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cffcec0cf333f3383cef038f0efc38fce
noncomputable def c554trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ffc0ff33fcfccff3ffcc0ff
noncomputable def c554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c554trl c554trr
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c554t⟩
theorem c554tll_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tll.values = true := by
  decide +kernel
theorem c554tlr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tlr.values = true := by
  decide +kernel
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c554tll c554tlr (by decide +kernel) c554tll_closed c554tlr_closed
theorem c554trl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554trl.values = true := by
  decide +kernel
theorem c554trr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554trr.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c554trl c554trr (by decide +kernel) c554trl_closed c554trr_closed
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 1300397457
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0230380f100c003c30c4c0d
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 7700397457
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0230380f100c003c30c4c0d
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 15380397457
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230380f100c003c30c4c0d
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 20500397457
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c40fc33f3cfc30f3c3c00c00f000f033c
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0e333803ff037c0233c43f13034c0e
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 21780397457
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230380f100c003c30c4c0d
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 532437457
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0230380f100c003c30c4c3d
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 1172437457
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3c30c7c31f0f033c00c003c30f0f3c
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f038ccef33bc02f3c4c3df0f4c0e
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 1300477457
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0230380f100c003c30c4c3d
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 3860477457
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00800e30380f100c003c30c4c3d
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 7700477457
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380cff30bc02fc08c0e30f4f3103c403c00c033030c4f3d
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 14100477457
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff303bc3df0080ff03c4c31f0c4c3c00c003cf0f0c3d
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 15380477457
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0230380f100c003c30c4c3d
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 16660477457
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0230380f100c003c30c4c3d
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 20500477457
noncomputable def c568tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0cf0f3cfcf0c3c00c03f000f3c3c
noncomputable def c568tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1f3c43f13fc40f1fff0c31f0c4cf1
noncomputable def c568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c568tll c568tlr
noncomputable def c568trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccef008c0ef038ffdf0f4cfdf3f7ffd
noncomputable def c568trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3f3bfce03ffcff
noncomputable def c568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c568trl c568trr
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c568t⟩
theorem c568tll_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tll.values = true := by
  decide +kernel
theorem c568tlr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tlr.values = true := by
  decide +kernel
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c568tll c568tlr (by decide +kernel) c568tll_closed c568tlr_closed
theorem c568trl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trl.values = true := by
  decide +kernel
theorem c568trr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trr.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c568trl c568trr (by decide +kernel) c568trl_closed c568trr_closed
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 20485457
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf008c0e30c403000f00f1
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 4244645457
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff008c0e300c0f100c003c30c7002
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 4372645457
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e3038c0303c700200c003c30c7c02
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 5012645457
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203c7002f008c3100c033000f0f31
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f30ccf33303cf0ec30bcc230380ce
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 5076645457
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f033c00e3038c3303c700200c003c30c7c02
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 5652645457
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f3038003c00c0023008c3100c003c03c7c02
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part171
