import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c381M : Machine 4 := unpackMachine4 17051845587
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c403230c8c3c000030000f0f3c
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc0c0c3f30fc033038f0e300cf03
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 17055045587
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0300fcc320000c3c00c4c0e
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 17064645587
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc0330fbc3e03ffc3130cbc3c0000c3c00c7c32
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 17067845587
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc0303fcc32f0cbc3c0000c3c00c4c3e
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 17071045587
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0300c400030f0c32
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 17077445587
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c3ff0ff033cfbc03f30cf3200c4c323cf00000c00c3c03f0c3e
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 17083845587
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8c3ef0f8c320000c3c00c43f2
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33ffffef3f83fe3ffbc03
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 17087045587
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0300c400030f0c32
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 18306245587
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff00cc3f00c400030f0c32
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 20866245587
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc3f3fcbc0303fcc3200c433133f00000f00c3c3ff0cf2
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 22149445587
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ccf0f3c00c4c3c0000300c0f033c
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc3f30ff033cc8ccef00c0c3
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 22165445587
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff030fcc3f00cf32333bf030fc4f3c00c4c3c00003000cf0c32
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 22171845587
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c43f100c8c3c000030000f0f3c
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc0c0c3f30fc030c38cce300cf03
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 22175045587
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc83f130c80310000c3c3cf00f1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfff033c38ccef00fcc3
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 22197445587
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80310fc4f3c000030030f03fc
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c3ff0ff0333f8ffef00fcc3
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 22207045587
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffef00c0ff0fc4c320000c3c00c4cfe
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 23429445587
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320ff003130c8f3c000030030f00fc
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffff0c0ff33ffcc30f3bc03fc0c3c3
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 23435845587
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc800e3cc8c320cc80f200c433c3cf003c000030030f0032
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff33fcc3f330fcc33cfcf03fc0cc0303383cef00c0c3
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 23439045587
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0f3bc0303fcc320000c3c00c43f2
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 23445445587
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33ffcc3f00ff03ff0c3f230c8f323cf00000c00c3c00c43ce
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 23451845587
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8c320cc8f320cf0f3c000030030f0031
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffffc303fccff330fcc3f00ff03030cfc3
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 23455045587
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33ffcc30c0ff03ff0c3ce3cc83f200c400030f0f3c30cbc03
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 23461445587
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0ffbc0333fc03130c8cfc0000c3c3ff03f2
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 23467845587
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc320fc80310000c3cf0f0c32
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffffef3f83fe3ffbc03
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 23471045587
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ffbc0303fcc320000c3c00c43f2
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 23477445587
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc8cfe33c8c323cc83f200c4f3c0ff03c0000030030f0331
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffcfc0fff3fc3c3ff0ff033ffbc03f30fc3f
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 23483845587
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc0303fccff30c83f20000c3c00c43fe
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 23487045587
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c323cc8f3c000030030f0031
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fc3c3f00ff03f30ffc3
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 24706245587
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc303ffcc3f00ff030f0c03130c8c3c00003003cf0f32
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 450293367
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300c8c32300c00d000000c00c4c0d
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 450293387
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c800300c40000030c0d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 3010293527
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0d0c037300d00cc7c031f30c7c331f30f3c03c030f0f0c00000000c0000f00031
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc0f3c30cf00f3f00f30f23c00cf303cccc83c32cf0c830320cc37330dcc0c830f2
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211981) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211981) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 4290293527
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf00f0c3cbc0320c0cb3003f0034003100cc400c000000f000000f0300d
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 15810293527
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8a040004de228101526a3f2d0054ab2acb40152fcab2d0a9680d47c4000b95666900003f3379400000351e500001a8f10000000000400000666f1000000accde50002d1f99a4
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x152fccdafc05480d46bf6c6e0000c0d2d88000b9a01520000c0c054ab336bf000b99bd2292d88006a5d000a0001228a96d1f954d000a001a894a96e55954d2a5a001a3440029a8f48a
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85860993) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x147e72ac80d47e66acccd47e66f7e54aca80030000), (unpackWindows 5 3 5 0x25b12a5a02a40028000), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85860993) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 453493547
noncomputable def c415tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c000f0303c030f0030000000c00033000c300
noncomputable def c415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f034f00d0f03400f10c0c40c310f0c4300d
noncomputable def c415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c415tll c415tlr
noncomputable def c415trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e3f0c833323ccc8f0323cc3400cd0c0c83c32
noncomputable def c415trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30ff3033c30ffc033c00ff0033f00cf303
noncomputable def c415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c415trl c415trr
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c415t⟩
theorem c415tll_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tll.values = true := by
  decide +kernel
theorem c415tlr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlr.values = true := by
  decide +kernel
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c415tll c415tlr (by decide +kernel) c415tll_closed c415tlr_closed
theorem c415trl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trl.values = true := by
  decide +kernel
theorem c415trr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trr.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c415trl c415trr (by decide +kernel) c415trl_closed c415trr_closed
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 456693547
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c7c031003c430f1f00f0003100000003c300f0c031
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0030c038f00efc0383032fc3c4300dcc0373032
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 459893547
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330033c00c30320c034c0320c03800f100034003c000003000000c4c00d
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 463093547
noncomputable def c418tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc310f0f000310c0c4303c000000300000f00c3c
noncomputable def c418tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334330d3cc343c0d003c4300d3c034fc0d
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c418tll c418tlr
noncomputable def c418trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0030c0383c0e3000c33323c0c83c323f0c8f332
noncomputable def c418trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30ff3033c30cc3033300cfc03ff00cf303
noncomputable def c418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c418trl c418trr
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c418t⟩
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tll.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tlr.values = true := by
  decide +kernel
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418trl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trl.values = true := by
  decide +kernel
theorem c418trr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trr.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c418trl c418trr (by decide +kernel) c418trl_closed c418trr_closed
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 469493547
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230380f1000003c00c4c0d
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 472693547
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033034c3230380f1000003c00c400d
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 475893547
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0330c800e303800d3034031000003c03c4032
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 485493547
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033034c3230f80310003c0000f00f1
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 488693547
noncomputable def c423tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd726c9af0055c1b26bc5bd706c9af0055c9b26bc000126c9a5005580d06bc0000000040000000d0694000106c9a516f580d06bc
noncomputable def c423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1560019f04002b64d92d2aded9364b5eb7b64d92d000a68364b4ab79a0d92d00006834a04000364d281000a001a095eb79a0d92d
noncomputable def c423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c423tll c423tlr
noncomputable def c423trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa03416d8002800048a2ade0002a69eb78000a9a5bd6d935f24ab7800685501566835f256f59a0d7c90156d935f25eb78006855
noncomputable def c423trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16fa80003032adf26c96d9eb7c9b25b601520000c0deb7c1b25b67ade03416d8002c1b25b62adf06c96d8002c9b25b6
noncomputable def c423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736453526966) c423trl c423trr
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577729419201) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x126ca0d900d06c9a68340030000), (unpackWindows 6 3 5 0x1eb7956f5bd602ac0028000), c423t⟩
theorem c423tll_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tll.values = true := by
  decide +kernel
theorem c423tlr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tlr.values = true := by
  decide +kernel
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c423tll c423tlr (by decide +kernel) c423tll_closed c423tlr_closed
theorem c423trl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trl.values = true := by
  decide +kernel
theorem c423trr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trr.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736453526966) c423trl c423trr (by decide +kernel) c423trl_closed c423trr_closed
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577729419201) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 491893547
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x334330d3cc343c0d0c034f00d3f0340c310f0f000310c0f0000000c00003c030f000f1
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0c3fcc0cf0c3ff00ff0033f00cf3030f0f8f3320c0f8fc323c0c83c320ccc8f003
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 495093547
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80f1000003c00c4c0d
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 501493547
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef00cc3e3034c3233f803103c40fc000003c0ff03f1
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 504693547
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff0330f8c323cc8f3e3c340f1303403c000030000c40cd
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 3010293567
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cbc0310c037300df00f0003100000003c300f0c031
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f3c00c300f3c03cf0f2003c830f2cc3cbf0f2
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 4290293567
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0030c03c00f2300c83032cc00c000d30034003c000003000000c4300d
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 8130293567
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f2f00cc0d000003c00c4c32
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 9410293567
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30c80f2f00c00d000003c00c4c0d
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 11970293567
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003f00c00f3034c32000003c00c40f2
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 14530293567
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30c80f2f00c0310003c0000f0c0d
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 18370293567
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00cc0d000003c00c4c32
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 20930293567
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc0303c83f230fc03130340fc000003c0ff0c32
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 22210293567
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ff30cc3ff00cf3203cbf030334c0d3c3403c000030000c4c32
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 24770293567
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c80f233c8331000003c00c4c0d
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cc3ff0fccff
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 3010293587
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330d0f0373c0d0c0340331f0cc7300df00c7cc3c000c7c03c00000003c030f3cc31
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03cfc0f0030cfc033cc0cf0c3cc3cb33320c3c83c320c0cb3032cf0c8f003
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 4290293587
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cf00fcc00c30320c3c8f0030c0340331f0034003c00000f000000c7c032
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 15810293587
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df0c43313037c3c000003c30f0031
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fc0c3f0c8cf2f00fc3f
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 22210293587
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334c0d3c34031000003c0cf0331
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcc3f0fff033cc8cf2f00c0c3
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 469509207
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3bc03303400000c4c32
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 479109207
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030038003303400000c4c32
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 3061509207
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30320cc37330d0f034300dcc0373c0d00cc7c031f30c4f0c00000000c0000c7c331
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc0f3c30cf00f3f00fcc3e3c00cf303f00fb30f2000fb33320f0cb3c320c3c80c3e
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 9461509207
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf200fbc030cc4c0d00000c000c4c32
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 12021509207
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0300f8003003cc0d30c803100000c00cc4cf2
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 22261509207
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8f0d333433100000c000c4c0d
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcc3f0ffc0333c803e0cfbf03
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 24821509207
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c833100000c000c4c0d
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff00c3c3f0ffcff
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 14587909207
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c803ef00cc0d0003c0000c4c32
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 8130317207
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c00f303400000c4c32
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 10690317207
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003300fc03303403200000310034c32
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 20930317547
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8c0d3c343cd3ff003100000c033f0331
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc03ff0fff3ffc0fcc33fcbc030c0ffc3
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 22213517207
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c70c00003000cc00031
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3334f0d03c4c0df037f0d
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c453tll c453tlr
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff30c03ff0fc3033c3bc03f3cbc323ccbf32303bf03
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 22245517207
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c8c3ef00c0f10003c0000c4c0d
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 23509517207
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00fcc3ffc0c0cef00fcc33cc8f0d30c8031000030030340f2
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 450373227
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330f4c3203300000030031
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 1730373247
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc0f3000c00003000cc030c0
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4f31fcc7c31f33003130c4331
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbf3d30cb33d30f7c3d0cf4f3d
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fcc3f03fc03fcc8cf2f3cbf03
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 3010373247
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc7c03100cc4f33100333c0cc0000000c0f03000031
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03ff0f23c00cf00f0c0cb3032c00f4303dcc0f430f2
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 4290373247
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc70cc3333ccc3303cc000000c0c3000cc
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dc0f4c3df0f7f310cc73313cc403d
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccb0f233c8c323cf7f3dc0cb332
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3ccc3f00cf03fc0fcc3
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 8130373247
noncomputable def c460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0cf030cc000000c0c303cc0
noncomputable def c460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc70313333ccc00c4331
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c460tll c460tlr
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fcc3f03fc0333cbcf2fc0cc323cf7f3d0cf703d30f7c3dccf4f32
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c460t⟩
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tll.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tlr.values = true := by
  decide +kernel
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 14530373247
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f40313333ccc0cc4cc0f303f000003c0003000cc
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff0333cbc03f30ff3d30cb33df0f433d3cf4f32
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 17090373247
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f433dc0f433100f4c3df3300cc3330cc000000c0f300031
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff03f3cbc03f30cf32fcc8c323cf7f3df0c8cf2
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 453573267
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c800e00c40000330c3d
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 456773267
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c800e00c40000330c3d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 463173267
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c00e000cc3d00000cc00c4c32
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 469573267
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c800e00c40000330c3d
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 472773267
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c800e00c40000330c3d
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 479173267
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c00e000cc3d00000cc00c4c32
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 488773267
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0300fb03e30c8c3df0f7c32c0c7ccc00c70cc00000cc3330c31
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 491973267
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c803e00c40000330c3d
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 3010373287
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30cbc0300c40000330c3d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 4290373287
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c70cc3333ccc3303cc000000c0c3000cc
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf7c3d0cf733d00f703dccc4f31fcc4c3d
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c472tll c472tlr
noncomputable def c472trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f0f233cbcf2ccc8f32c0c8c320cc80f2
noncomputable def c472trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc0f0c3f30f003f00ffc0ccc3f30cc0f
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472trl.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472trr.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 15810373287
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff00c03f30c8c3df0f7c32c0c7ccc00c70cc00000cc3330c31
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 17090373287
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30cbc0300c40000330c3d
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 450373327
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cc323ccbc0300c4c3d00003000330f3d
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 3010373347
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc403313ccc400310000000ccf0333c031
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03cf0033c03c30f2cc0f43032cc0cbf0f2
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 4290373347
noncomputable def c477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc70cc3333ccc3303cc000000c0c3000cc
noncomputable def c477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dc0f4c3df0f7f310cc73313cc403d
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c477tll c477tlr
noncomputable def c477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccb0f233c8c323cf7f3dc0cb332
noncomputable def c477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3ccc3f00cf03fc0fcc3
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c477t⟩
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tll.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tlr.values = true := by
  decide +kernel
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trl.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trr.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 17090373347
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf433130f7c3d3333ccc00000c00330031
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffc03fc0fcc3fcc8cf230cbc323ccbcf2
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 4290373367
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x226c99d00000008a040003262281ac173b4ed00055ced3b405c173b4ed0170aced3b40ac16044ed000558113b405c16044ed000000113714000000004000004d9310000013b4dc5170a8113b40
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ae089da7560b822769d582e000227561585a769ad2ae0002275615800089d52ae169da6b615822769ad000b69da6b4ab822769ad000a00226b4002a2769ad82e089da6b60b85a769ad
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94816669) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85613b4d76805580004038560044d768ab84ed3ab282e0044d76a0b84ed35da85600002a88002cd9358a82e00002a880005a6e38282e169da754000226e382000a0001628ab80113ab2
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xac1769da13d70ada7684f5c2a89da13d705a27684fac1689da13d705da7684f015689b213eb05800884f5c2a002213c003ced363bac2a000100c003811363b5c16002213c055da6c84f
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1583366538243) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736681748949) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5a7644ed3b4e6c98113b4d889b00040000), (unpackWindows 9 3 5 0x2e15856105c0ab8560b5c1602ac0028000), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94816669) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1583366538243) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736681748949) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 9410373367
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3230f433d3cf403100000c00330331
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fcc3f03ff033cc8cf2f00ccc3
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 11970373367
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc833d3cf4c3200c433100000c00330c3d
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c00f303fc0ffc0ccc333c8003f00fcc3
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 22210373367
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc320cc8cfd0cf4f3d3ff40310cc40cc00000c00f30c3d
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffff0fc3ffcfccc3f30fc0333c8ff2fc0cfc3
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 24770373367
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc83323cf4c323cc833130f40cc00000c000c433d
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffcfc3ff0fcc3fc0ccc30f0fc3f
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 450373387
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cf32f00c30330f4f3d00000cc00c4c32
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 450373427
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3d30c80fc0003c0030f0031
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 450373447
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cbc0300c400003f0c3d
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 453573467
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03303bc0e30c8c3df0f7c3230c7cfc00c40fc000300033f3c31
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 456773467
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330f4c32303803100000fcc3f3031
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 463173467
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f03b003f0cbc3d30c8c0ef0c403130c4cfc00000fcf3f0c3d
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 469573467
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc323038031000003c03f0c3d
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 485573467
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80310003c0003f0c3d
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 488773467
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00fc32f0f4c3230f8031f0c4cfc00000fcf3f0c3d
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 491973467
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc0330cbc3230f803130f4cfc00000fcf3f3c3d
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 495173467
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c3e00c400003f0c3d
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 501573467
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c3e00c400003f0c3d
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 3010373487
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f4c32f00c03100000fcc3f3031
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 4290373487
noncomputable def c497tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc70fc33f3cfc3303cc000000c0c3000fc
noncomputable def c497tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dc0f4c3df0f7f310cc73313cc403d
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c497tll c497tlr
noncomputable def c497trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccb0f233c8c323cf7f3dc0cb332
noncomputable def c497trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3ccc3f00cf03fc0fcc3
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tll.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tlr.values = true := by
  decide +kernel
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497trl.values = true := by
  decide +kernel
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497trr.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 15810373487
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc32f0f4c32f00c031f0c4cfc00000fcf3f0c3d
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 17090373487
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30cbc32f00c03130f4cfc00000fcf3f3c3d
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 3010373527
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc40cfc000c403c000000f0c03f30000fc
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cf0033c33c30320c0f7c33d0ccf433f2
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 15810373527
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c310cc4ffcfff003133f3cfc00003c003f03fc
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff2f00fc3f30cbc32f0f7cfdfff4cf2
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 453573547
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x235d96d98c150ad9a5b2372b6696c1506d9a5b17806ae7647e01ab9d92371b6696c5e065b9d91f90000c1815000654f000196cb14000000080000063cb145e40003061f8196e764
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x7e36d96d7578eb65b5d7e3006ad340159a5f415e3006ad3578db65b5d0050063c94000f2c5010006cb14063700195ac8d71ab663057c6ad98c0000021404014655f41
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 23581874572) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x5000242801463d02e8d700c8e4635eb9e38115fae78e0457c0323918d76e78e04015b65b7d005ad96df578d9a57715e31955dc5f8c6557717e36695dc457db9e381
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x149000180e34c0006038d7ad9829a35db660a615f6d9829857eb660a65e31ab727978d96dc9e7e365b727a35c01a4565e30004cc9f8c00133215f0069159f8c6adc9e
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 362205230) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 135538301789) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x1ab65bad96d918f006000), (unpackWindows 6 2 6 0x7e35e315f8d7005000), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 23581874572) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 362205230) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 135538301789) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 469573547
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f10fc40fc000003c0cf0031
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cf0e30c8f323038cce
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 485573547
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333f8ffe3ff4c3d33f4c3200c43fcfff00fc0003c3cf3f03f1
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 491973547
noncomputable def c505tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd759d66f0055c6759bc5bd719d66f0055d6759bc000159d5a5005580d19bc0000000040000000d1694000119d5a516f580d19bc
noncomputable def c505tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ade001a374002ceb3aad2adf3aceab5eb7ceb3aad000a68ceab4ab79a33aad000068b4a040004ead281000a001a295eb79a33aad
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c505tll c505tlr
noncomputable def c505trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ade034573805580067c65bd60019f18ab780d15ce000a03456d8002c6755b6000a0001228ab78000b9a7ade0002e68002d6755b6
noncomputable def c505trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16fb800030301573acdf596f5ceb37d601520000c0c0559a337d67adf19d5738ab7d6755ce7adf59d57396f59a337d6
noncomputable def c505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736526554574) c505trl c505trr
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110842235101) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x159d633aceb3346603440030000), (unpackWindows 6 3 5 0x1eb7956f5bd602ac0028000), c505t⟩
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tll.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlr.values = true := by
  decide +kernel
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505trl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trl.values = true := by
  decide +kernel
theorem c505trr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trr.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736526554574) c505trl c505trr (by decide +kernel) c505trl_closed c505trr_closed
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110842235101) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 501573547
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3233f8ffe00c43f100000fc0ff0c3d
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 5570373567
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0cbc0310c0f7303df03f000310000000fc303f0c031
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33cc00ff003c30cffcfcb00030cfcb33f23cfc8f003
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 8130373567
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3d3cf40fc000003c0cf0031
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3ff0303c83f2f00fcc3
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 9410373567
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3230f433d3cf403100000c003f0331
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc0ffc3ff0333c83f2f00fcc3
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 11970373567
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccffc0c003f00fcc33cc8f3d30c803100000fc30f43f2
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 20930373567
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f2f00ccff00c4c3d00000fc0ff0c32
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 22210373567
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d33f43fd0ff003100003c003f0331
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc0333c83f23fcbc3f
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 24770373567
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c3233c833100000fc00c4c3d
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff00c3c3f0ffcff
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 3010373587
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f4003103cc400fc00000f0c03f3000cfc
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33c03c33c33c33f2f0cf4333d0c0c8f003
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 15810373587
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f433100c7c3130f43fc3ff0cfc00000fcf3f3ffc
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0fc3f0ffccf23fc8c323ff7ffdf0cbc03
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 22210373587
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffc0333c8ff20f0cffd30f4cfd00c400003f03fc0cc4c32
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 453581227
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c3dcfc70310fc4ff1cf330cc0f3300c000000c0330031
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc03f338c323338fce3ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 453581247
noncomputable def c518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c70cc0003000c0333cc
noncomputable def c518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7ff100f73f103c70f10fc4ff1
noncomputable def c518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c518tll c518tlr
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cfceff38ccef0c8c0ef33bffdcff4ffdf3f40fdc3f4cfd0ff4c32
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tll_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tll.values = true := by
  decide +kernel
theorem c518tlr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tlr.values = true := by
  decide +kernel
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c518tll c518tlr (by decide +kernel) c518tll_closed c518tlr_closed
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 453581267
noncomputable def c519tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130c43cccf30031c0300cc000300000330cc
noncomputable def c519tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4ff1ffc403df3c43f103c70f133c73f1
noncomputable def c519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c519tll c519tlr
noncomputable def c519trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8ffdfff4032f3f43fd03f70fd33f73fd
noncomputable def c519trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cfceff38c03333bcce303bc0e03383ce
noncomputable def c519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c519trl c519trr
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c519t⟩
theorem c519tll_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tll.values = true := by
  decide +kernel
theorem c519tlr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tlr.values = true := by
  decide +kernel
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c519tll c519tlr (by decide +kernel) c519tll_closed c519tlr_closed
theorem c519trl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519trl.values = true := by
  decide +kernel
theorem c519trr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519trr.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c519trl c519trr (by decide +kernel) c519trl_closed c519trr_closed
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 453581287
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f1fcfc403f10cfc733f1000c4c03100000c00cf0033c031
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300033c00c30ce3c33bf0cef03f43032cc0f400fd303f73032
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 453581327
noncomputable def c521tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30c30330330030030cc0c330003c0000000c0000c000c300
noncomputable def c521tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3d0f0f4003d0c0f4f03d003c403f1000c430310f0c40ff1
noncomputable def c521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c521tll c521tlr
noncomputable def c521trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3320c038f0320f0c8fc320f3f403fd3ccf400fd0c3f43032
noncomputable def c521trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c3ff30ffc033cc0ff3033c00ff0030c3383cce0cf38fc03
noncomputable def c521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c521trl c521trr
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c521t⟩
theorem c521tll_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tll.values = true := by
  decide +kernel
theorem c521tlr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tlr.values = true := by
  decide +kernel
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c521tll c521tlr (by decide +kernel) c521tll_closed c521tlr_closed
theorem c521trl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521trl.values = true := by
  decide +kernel
theorem c521trr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521trr.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c521trl c521trr (by decide +kernel) c521trl_closed c521trr_closed
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 453581367
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303f4c3233383f1000300c00c4c3d
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 453581387
noncomputable def c523tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x310c0c4c30c30330cccc30c00c00c00000c00033000cc0c
noncomputable def c523tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33d003f40c3d0f0f4fc3d000f4303d003c403f103fc4f03d
noncomputable def c523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c523tll c523tlr
noncomputable def c523trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce0f338f3320c0383c0e3c0c83c320f3f403fd0c0c8fc32
noncomputable def c523trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c3ff30c33033cc0ff3030f00cfc030c00cf003fc00ffc03
noncomputable def c523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c523trl c523trr
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c523t⟩
theorem c523tll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tll.values = true := by
  decide +kernel
theorem c523tlr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlr.values = true := by
  decide +kernel
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c523tll c523tlr (by decide +kernel) c523tll_closed c523tlr_closed
theorem c523trl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trl.values = true := by
  decide +kernel
theorem c523trr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trr.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c523trl c523trr (by decide +kernel) c523trl_closed c523trr_closed
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 453581427
noncomputable def c524tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c524tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c524tll c524tlr
noncomputable def c524trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c524trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcce3f3bfce303bc0efff4c32f0c8cce
noncomputable def c524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c524trl c524trr
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tll_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tll.values = true := by
  decide +kernel
theorem c524tlr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tlr.values = true := by
  decide +kernel
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c524tll c524tlr (by decide +kernel) c524tll_closed c524tlr_closed
theorem c524trl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524trl.values = true := by
  decide +kernel
theorem c524trr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524trr.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c524trl c524trr (by decide +kernel) c524trl_closed c524trr_closed
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 453581447
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fdffc73f13fc4c3d30c4031c0c70fc000303ccff03f1
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef00fccef0c8cce3f38ffdfff43fd33f7cfdcff4c32
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 453581467
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dffc4c3dcfc7c310fc4ff1c0c73fc00c703c0003000c3f0c31
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033f3bfce333bc32303bccefff73fd3ff7cfdc3f4cfd0ff4c32
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 453581547
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c3d0fc4cf1f3c4ff130c73fc00c703c0003000c3f3c31
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc03f33bc0e3338fce30c8ffdfff7cfd03f4cfd0ff7c32
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 456781207
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d03f703d3fc7ff130f7cf10fc7031000003133c73f1
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef00fccef038cce3f38ffdfff43fd33f7cfdcff4c32
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 459981207
noncomputable def c529tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f10000031c0c4cf1
noncomputable def c529tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7c3d00f703d30f40fd
noncomputable def c529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c529tll c529tlr
noncomputable def c529trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e003b00e303b0323ff7ffd00c8c32
noncomputable def c529trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033f3bfce300c3cec338ccef33b3ce
noncomputable def c529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c529trl c529trr
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c529t⟩
theorem c529tll_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tll.values = true := by
  decide +kernel
theorem c529tlr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tlr.values = true := by
  decide +kernel
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c529tll c529tlr (by decide +kernel) c529tll_closed c529tlr_closed
theorem c529trl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529trl.values = true := by
  decide +kernel
theorem c529trr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529trr.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c529trl c529trr (by decide +kernel) c529trl_closed c529trr_closed
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 1743181207
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f10c0f433f1ccfc4f3f1300c7c031000030000000c403f1
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003cf0cefc338f0030c0cb3032003f4c0fdf03f430ce
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 8143181207
noncomputable def c531tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1000f43c31003c403f10cc0000310000030000f0003031
noncomputable def c531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30323c0c830fd0f3f403fd3f0f4f33d3c0f40c3d0f0f400fd
noncomputable def c531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c531tll c531tlr
noncomputable def c531trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0033300c33ce3000cf0030f03830ce3f0c8f3320c0383cce
noncomputable def c531trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cf3333cc00f3303cc30ffcc0ff0c3ff00cc3033cc0ffcc3
noncomputable def c531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64515) c531trl c531trr
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c531t⟩
theorem c531tll_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tll.values = true := by
  decide +kernel
theorem c531tlr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tlr.values = true := by
  decide +kernel
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c531tll c531tlr (by decide +kernel) c531tll_closed c531tlr_closed
theorem c531trl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531trl.values = true := by
  decide +kernel
theorem c531trr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531trr.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64515) c531trl c531trr (by decide +kernel) c531trl_closed c531trr_closed
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 469581247
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bc0303f4c3230380f10fc430c000000c00c4c3d
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 469581327
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30ccce30c8f32f00cc3d3cf4031000030c0fc40fd
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 469581347
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30ccce30c8f32f00cc3d3cf4031000030c0fc40fd
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 469581367
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f403d30f4f3d00c40f1000000c0c303f1
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc033c0ff033c38cce30c8f323038c03
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 469581387
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3000cf32333bc0303f4c3d3cf4031000030c0fc4c32
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 469581447
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c3d0fc4cf1f3c4ff100c4f3cfcf3c3c0000c3c0cf3c31
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc03f33bc0e3338fce30c8ffdfff7cfd03f4cfd0ff7c32
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 8159181207
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc30c3fc033cc8ccefc0cf3d03f43f1000003130f4c32
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 485581227
noncomputable def c539tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc03330ccf33300c00030000033c0c
noncomputable def c539tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4c31ff30031c0c7c31
noncomputable def c539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c539tll c539tlr
noncomputable def c539trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd30f7c3d03f4cfd
noncomputable def c539trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cffefff8cfefff4c32f0cbcfe
noncomputable def c539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c539trl c539trr
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539tll_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tll.values = true := by
  decide +kernel
theorem c539tlr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tlr.values = true := by
  decide +kernel
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c539tll c539tlr (by decide +kernel) c539tll_closed c539tlr_closed
theorem c539trl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539trl.values = true := by
  decide +kernel
theorem c539trr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539trr.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c539trl c539trr (by decide +kernel) c539trl_closed c539trr_closed
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
