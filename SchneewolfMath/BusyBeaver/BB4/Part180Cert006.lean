import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c373M : Machine 4 := unpackMachine4 16310637217
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf3c40cd33340f100c3030f0c4cf1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf330fbc3e0ccfc3f
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 16312237217
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf3c40cd33340f100c3c30f0c4cf1
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf330fbc3e0ccfc3f
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 21430477357
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f803cd0c0f83f0d0cc340f0d0033403f13cf3000f13c3300030003c030cc0cf30030d
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fffc3f3c3fc0c3f3c0fff03f3f0fc33f30c3ccf0f303ccc0c3300ccc33330fcccf3f3
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 21430477377
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf3e0ccccf30334c3e00c0ccc03c433e
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 21430477577
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80cd0f340f100c0cfc3ff03f1
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf30ff8ffe0cccff3
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 23990477217
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fcc3e33f80cd00c00f10f34ffe
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 1206637257
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x33303308303e003c4003000c3000cd
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1206637437
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833303080cd0f34c3e0cf0ff000f0f3000c0c3033c00f1
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1206637497
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03343cd03080f100c003c0cf03f1
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30cccf3333ccffe03f8cfe0ff8c33
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 2487117217
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c333003ccfe30f8f3e3ff83cd0fc40cd0fc00300cc00f003c40c2
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 15287117217
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3cf80c230f83330334ff003c4f3000c0c3033c03cd
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1208237257
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd30f34c0cd30fc400cd33334c0f1333c43f0c000c0330c003c403f1
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf330fccc03330f3fb3cfe0cccc30fecc3fb333e0c0fb303ecfcf80cfe
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1208237497
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc3333f8ffe0cccc3e0f340f203c403030f0f3c0334f3e
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 2488717217
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd3fc4cf10fc40cdcfc30f00fc333000c303003c00f1
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3c3c3333ffbffe303ff3e33fbc3e03c8c3e3cfbcfe
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 15288717217
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccc3f0cfcc3e0f34fcd03c8f3e
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 1079133257
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0230f83fd03f70fdcff70f1c0c40f1303003030c0cf0333303d
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1208733257
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3e33fb3fdc3f43fd30cb03d03c70f1333003030c0c0cc0c40fd
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 1079133277
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1f3c70f133c43f1f333c0c33330f000c00f030300f1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8033f0fb03e30f8cfefff73fd3ff7cfdc3f4cfd0ff7002
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 503933277
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303f700230f80f100c0c30303003d
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 567933277
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03e30f80fd00c0c0c03c7002
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1207933277
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf3c43f103f7ccc03c7c0c00c0c0c3330cf1
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0fe33fbcfec0f8c3e3ff7ffdc00bc3e
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1208733277
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdffc40fdcfc7cf10fc4ff1c3c7ccc03c7c0c00c0c0c3330cf1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8c33c3fbc3e03f8cfec0fbffdc0cb3fdf3f43fd3ff4c3e
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 505533277
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d03c4cf1f3c7c0c3333cf000c0cf03033ccc
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3c0f8c3ef0f8ffdfff7cfd03f4cfd0ff7032
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 569533277
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc30cfb3f230f8f3eccc80fdc0c8f0c00c0c0c03c70f2
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1209533277
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40fd33f4ff1f3c43f1ffc40f13f33fcc33300303033c0cf330cf1
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fff8cf3cffbcfe0ff8ffec3f8c3ef0fb0323ff7ffdc0f8cfe
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1207453297
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c40fd330830c00c03303030f0c
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf33330f8f3ec0cc0f3
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 1207773297
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0cc33e3cfb3333f080fd3308f0c00c0c0c03c4c3e
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 3830493297
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0fd00c0c0c03c4c3e
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 16630493297
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3fff3f40fd33f7c0c00c0c0c03c4c3e
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 15415453397
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230f80f100c0c0c30c40fd
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 15417053397
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf103f7c3103c4cf13333ccc00c0c0cf030c31
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff0f803ff3f7c3230f8c3f
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1079133457
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cfcf3f3c31f3c0c3c00c3c3033c3c3c
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c0230f83fd03f4cfdf3f4ffd
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 10295933457
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30fbc0200fbc3e33f40f103f7c3c00c0c3cf0c7cfd
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 23095933457
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f7c3103c43f1f0f0cfc00c3c3030f3cfc
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0fe33fbcfefff7c02f3f43fd3ff4c3e
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1208733457
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7c3103c7c3df0f0cfc00c3c3030f3cfc
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfef3fbffdf3f43fd3ff7c32
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 10297533457
noncomputable def c408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c408tll c408tlr
noncomputable def c408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbc32f3f4ffdfff7f32
noncomputable def c408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe3cfbf3ef3f8ccf
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tll.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tlr.values = true := by
  decide +kernel
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trl.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trr.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 23097533457
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d03f40f1fff3c310fc4cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3230f8ffdf3f43fdfff4cfe
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 1079133477
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd33f3cfc03c4c3c00c0cf0f3c3c3c
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc3ef0fbffdf3f43fd3ff7c02
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 10295933477
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e30f80fd00c0c3c03c7c02
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 23095933477
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f103f4cfd33f3cfc00c0c3cf0f00f1
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3f8c3f30fbc3e3ff7ffdf0080fe
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1208733477
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c40fd33f4cfc00c0c3cf0f3cfc
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3e3ff7ffdf0cbc3e
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 10297533477
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0cfbff230f8f3efcc80fdf0c8f3c00c0c3c03c7cf2
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 23097533477
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd03c43f103f7cfc3ff3c3c00c0c3c33f3ffc
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3e33fbc323ff7ffd30fbcfe
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 9590493497
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f4c3ef00c0f100c0c3030f003d
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 10870493497
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0fd00c0c3c03c403e
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 23670493497
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfe30f80fef00c3f103f4cfc00c0c3c03c43fd
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 10230493497
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433df3f00f130f4c3cf0f0cf000c3c30f3c0cfc
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30fbc33f03c3fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 11510493497
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff30cf80fd30f8f3c00c0c3c03c4f3e
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 24310493497
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f103f4ffc00c0c3c33f00f1
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3333f83fe3ffbc3f
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 9016733597
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d0cc40f13ff0cfcf3f3ffc30f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fc0f033fccf3fc8ffd33c8cfd3cf40fd0ff4c3e
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 11702493597
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f830303c403030f00fd
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 1079141217
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0230f8ffdf3f43fdfff40fd30f7c3df0c403033c3cf003c4cfd
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 1335461397
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c4cf1f3c7c0c00c30303033c31
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0f800f303fc0203f4cfdf3f4c3e
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 3895461397
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c0c00c0c30f0c3c0c
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f800f303f00233f7cfd000bc02
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 10295461397
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f7c3100c0c0cf0300f1
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc3e000bc0200fbc3e
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 14135461397
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7c3103c4c0c00c0c30f0c3c0c
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc0203f4cfdf3f4c3e
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 15415461397
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc3e03f7c0200ffc3103c7c0c00c0c0c30c4c3d
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 21815461397
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff008cfdf3f4c3ef0f40f130f7c0c00c0c0cf0c40fd
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 23095461397
noncomputable def c431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7f0cf0c7c0c00c03303030f0c
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7f3d03f7c3df3c43f130f4f3d
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80c2f30bc020ff4ffdfff7f02
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfe3cfbf3e03fbcfe
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tll.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 2615461597
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c0c3cf0f3c31
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333cc3e03f70fdf0080cf
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 3895461597
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7cf130f7c3df0c40f100c0c3cf0f0cf1
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0f80cf333f03ef3f7c0200f8c3e
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 9015461597
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03d00cf4303d3c3c7f0f13c0f7f031003c7f03c000c0f03c3c0c430f1
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33ff03e0c0f8f03e0c33cf0fdfc3f400fd3ccf7f33d0c3f7f002
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 10295461597
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf40fdf0f7cf130f4f3dfcc7f3cf0c7c3c00c0c3c3cf00f1
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff3e0cf8f3e033fcc230f8302f3f7c02fc0bc3e
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 14135461597
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff008c3e03fc0f130f7c3c00c0c3cf0c40fd
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 15415461597
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3e03f7c0203fc0f130f7c3c00c0c3cf0c7c3d
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 16695461597
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ef3f7c02f0f80fd30f7c3df0c403030f3c3c03c4cfd
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 21815461597
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf0c40f100c0c3cf0f03f1
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff33f80ff33ffc020ff4ffdfff4c3e
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 23095461597
noncomputable def c440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf3c31fcc7c3c00c033030f0f3c
noncomputable def c440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3d0fc7ff130f4f3d
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c440tll c440tlr
noncomputable def c440trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0f0bfc230fbf023ff7ffdf00bcc2
noncomputable def c440trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33fc3fefcf8cfef3f8ffe
noncomputable def c440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c440trl c440trr
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tll.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tlr.values = true := by
  decide +kernel
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440trl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trl.values = true := by
  decide +kernel
theorem c440trr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trr.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c440trl c440trr (by decide +kernel) c440trl_closed c440trr_closed
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 7735941377
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03ff002000f8303e003c4303d000c0300c3c0c400fd
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 7735941397
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03ff0020c0f8000f003c4303d000c0300c3c0c400fd
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 7735941577
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f4f03d00fc4303dfc0f4f031fc0c4f03c000c0303cfc0f000f1
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03cf0fe003f830fefc3fbf3fdfc00833fdfc3f403fd3cff4303e
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 7735941597
noncomputable def c444tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x96950000000ca0400046432816ddb28ca371b76ba328dc001b28ca3700db80002816dda0a3a371b7680ce8dc001a0a3a3700004a32180000000006000003a32180001a033a370006ba328dc
noncomputable def c444tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbb6f47473240dbc651cc9bb6e6747326edb8014cb9036e67473240dbd1d1cc96ddb28caeb5b76828ebad6ddae8caeb4006ca32ba5001a0002e94006ba32ba56dda033aeb6edb8006cb9
noncomputable def c444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73701013) c444tll c444tlr
noncomputable def c444trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6df20a39719b7cba325c66df20002868002ba3248e000b28c9239b7c80ce5c66dca0000c080dbc64b6e5bb6f192db940dbd1cb6e5036e672db96edb99cb6e5bb6f472db94002800048e
noncomputable def c444trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x36e0051d9eedb8014767036f19464deedbd1d1937000119464deedbc651937000147464dc0db99d1937bb6e67464deedb80067176df200029480db8006717000067464dc0dbd1d1937
noncomputable def c444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1888923887046) c444trl c444trr
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220091247817) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xa4a32746519468e899d1051c03380030000), (unpackWindows 5 3 5 0x5db7036edbb40068000), c444t⟩
theorem c444tll_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tll.values = true := by
  decide +kernel
theorem c444tlr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tlr.values = true := by
  decide +kernel
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73701013) c444tll c444tlr (by decide +kernel) c444tll_closed c444tlr_closed
theorem c444trl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444trl.values = true := by
  decide +kernel
theorem c444trr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444trr.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1888923887046) c444trl c444trr (by decide +kernel) c444trl_closed c444trr_closed
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220091247817) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 10295941217
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30fbc0200fbc3e33f7c3d03f40f100c3c3130f7cfd
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 11959941217
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e000c00f30f40fd00c3c3103c7c02
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 12599941217
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f40f100c00f0f0c43f1
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfe0ff7c0230f8033
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 20535941377
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33d0ccf4f33d0c0f7f0f1033c7f03d003c4f031fc0c4f0cc000c030ccfc330f0f1
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03ffccf8f03f0ccfbf03e00cf8f33efc008fcfdff3f40cfd3c3f7f0fd0f3f4303e
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 20535941577
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f433fd003f4303dfc0f4f0fd003c4f031fc0c4f0fc000c030fcfc3f00ff1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0fcf3fe00ff833fefcffbfffdfc0083ffdfcff40ffd3fff4303e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 23095941217
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f43f100c3c3103c4c3d
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fcc3e3ff7ffdf0080fe
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 24759941217
noncomputable def c451tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c7ff130f7f3100c0330f0c40f1
noncomputable def c451tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bffdf00bcfdfcf40fd33f4ffd
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c451tll c451tlr
noncomputable def c451trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3fbffe0f0cf3eff08c3ef0fbf3e
noncomputable def c451trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tll.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tlr.values = true := by
  decide +kernel
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trl.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trr.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 25399941217
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd03f4cfd0ff43f130f7c3100c03f003c7c3d
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fcffe30f8cfe0fcc0ff
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 440741537
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc7ffc0ff0ffcf0c40fc33f0c3c00c03f0f0f3cfc
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbc03f0c8c3e33f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 440741577
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf0c40f100c0c3cf0f03f1
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303f8cfef3fbc320ff4ffdfff4c3e
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 1080741337
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x328100016b0ca0400ac712b6c0001895ad5000aa712b6c05760000a0415de238934aeda9c470f015d8138914000000006000004ad6180aeca0027072bb6c711c3c
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdb5e04e232f6d7e2388cbaeda9c49f6abb6c7127dad94e000120ebb28000382000a000163800acad6dad00016b2ea5400a8000dad05778959b64002cad658e
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47765) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x311c013895ad895a38927128e229c440048000), (unpackWindows 5 3 5 0x2bb002b5db6bb28000), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47765) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 1080741357
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f7c3100c0cccf3300f1
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8c3ef0f8cfd3cf7f3d03f7cfd
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 1080741377
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33dfccf7f03dfc3c4303d0ccf7f031003c7f0cc000c0f0cc3c0c4f0f1
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33efc0cc333e0c0fbf03e3ccf8fcfdff3f40cfd3c3f7f0fd0f3f7f032
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 1080741537
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0cfc3230f8cfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 1080741557
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3230f8ffdf3f43fdfff40fd30f7c3df0c403033f3cfc03c4cfd
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1080741577
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf0c40f100c0cfcf3f03f1
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffef0c8c3e0ff4ffdfff4cfe
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 1208741217
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc323ff7ffd30fbcfd03f4cfd30f4030f0c40f1f0f43fd
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 1337061397
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d0fc4ff1ffc7cccf0c70f000c00f033300f1
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f33fbcfe0c3fffdf0c83fd33f7cfd3ff4c3e
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 2617061397
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0f30fb0fdf0c830f30f40f1c3c7ccc00c0cccf0c40fd
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 3897061397
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdf0f43f130f40fdf0c4cccf330ff000c03f0ffc00f1
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3cffe30f8cfe0c3f0f20fcbc323ff7ffd03cb3f2
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 10297061397
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ff33c31fcc7ccc00c00f03330fcc
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3d0fc7ff130f4f3d
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3cbff200fbc323ff7ffd00cbf32
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffff830f3c3fcfe3cfbf3e33f8ffe
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 14137061397
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f7c3d3333ccc00c0cf0f3c3c31
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30f833f3cffffdf3f43fd3ff7c32
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 15417061397
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f7c3100c0cccf3300f1
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3e33f7cfdf0cbc3e
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 21817061397
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7f3d03f7c3dffc4c3d3cf40f1f0c7f313f300303333cccff33cf1
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3f8f3efcfbffe30fbcf2ffcbc323ff7ffdfccbc3e
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 23097061397
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ff33c31fcc7ccc00c03f03330fcc
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3d0fc7ff130f4f3d
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbf323ff7ffdf0c80f2
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cffcfefcf80fe33f8ffe
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 2617061597
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf30fb0fdf0c83cf30f40f1c3c7cfc00c0cfcf0c40fd
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 3897061597
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfdffc4c3df0f40f10fc7cfc00c0cfcf0c4ff1
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf33fbcfe0f3cc3e03fbffd0ff4ffdf0cb0fe
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 9017061597
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf4ff3dfc0f7f3f10c0f40f3d0cfc7f031003c7f0fc000c0f0fc3c0c4f3f1
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3ff0fe0c0f8f0fe0cf3cf3fdfcff7f0fd003f4f0fd0cff7f032
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 10297061597
noncomputable def c473tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff3c31fcc7cfc00c00f033f0ffc
noncomputable def c473tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3d0fc7ff130f4f3d
noncomputable def c473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c473tll c473tlr
noncomputable def c473trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230f83323ff7ffdf0cbf32
noncomputable def c473trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffff83cf3f3fcfe3cfbf3e33f8ffe
noncomputable def c473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c473trl c473trr
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tll_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tll.values = true := by
  decide +kernel
theorem c473tlr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tlr.values = true := by
  decide +kernel
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c473tll c473tlr (by decide +kernel) c473tll_closed c473tlr_closed
theorem c473trl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473trl.values = true := by
  decide +kernel
theorem c473trr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473trr.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c473trl c473trr (by decide +kernel) c473trl_closed c473trr_closed
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 14137061597
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0c8c3e0ffc0f130f7cfc00c0cfcf0c40fd
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 15417061597
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0c8cfdf3f4c3ef0f40f130f7cfc00c0cfcf0c40fd
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 16697061597
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf0c40f100c0cfcf3f0c3d
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffcc3e3ff7ffdf0c8cfe
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 21817061597
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf0c40f100c0cfcf3f03f1
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcffe0ffcffff0c8c3e0ff4ffdfff4cfe
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 23097061597
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7c3103c4cfc00c03f0f3f03f1
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffcc3e33fbc323ff7ffd0fc83fe
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 7737541377
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f032ff0c83c3d003c4303d003f4fc313ccc43f0c000c0330c3c0c4ff31
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0f0f8f0cf3f33ffff20c0fbfcf2ffccbf0f2fcfc80c3e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 7737541397
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f032ff0c83c3d003c4303d003f4fc313ccc43f0c000c0330c3c0c4ff31
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0303cf0cf3f33ffff20c0fbfcf2ffccbf0f2fcfc83c3e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 7737541577
noncomputable def c481tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf1fc0c400f1fc3c7f33c000c0333c3ccf0f031
noncomputable def c481tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f400fd0c3f4f33d0c0f4f03dfc0f7f33d
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c481tll c481tlr
noncomputable def c481trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e3cff7f3fdfc0c803fd0f3f4fcfdff3f433fd
noncomputable def c481trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33ffcfe3c33c3cfefccf830fe033f8fcfe
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c481t⟩
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tll.values = true := by
  decide +kernel
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlr.values = true := by
  decide +kernel
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trl.values = true := by
  decide +kernel
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trr.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 7737541597
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbb6e0000a040000003281001b28ca371b76ca328dc036e0000a05b7680ee8dc001ae8ca3700004a32180000000006000003a32180001a03ba371b76ba328dc
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xdb9dd1cc9bb6e7747325b76ba32bad6ddb28caeb6edb8007cb9001ae8cae94006ca32ba500000025a540004649695001a0002e95b7680eebad
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73675393) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae8c9238002ca3248ebb6e0055b95b728000382000a00012380dbc64b6e5bb6f192db940db9dcb6e5bb6f1947325b768000bd5bb6e772db940db80156e5
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xdbc651937bb6f19464dc0db9dd1937bb6e77464dc0004651937036e001dc5eedb80077176df203b9719b7cba325c66df328c97180001dd1937
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1888846088862) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58995317961) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x128c9d1946513ba203b80038000), (unpackWindows 5 3 5 0x5db7036edbb40068000), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73675393) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1888846088862) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58995317961) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 10297541217
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdf3f4ffd03f4f3dfcf4cfd30f7cf1ffc7f3100c3c3103c7c3d
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fcfefffbccf3cfbc3e0cfbff2fccbcf230fbf3e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 11961541217
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dffc4c3df0f40f100c3c31fcc7cf1
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc8ffd03f4cfdf3f7ffd
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe000ff3e30fbc3e3cfbcfe
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 12601541217
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43f1ffc4c3dfcc40f100c00f0f0c7cf1
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323ff7ffdf0cbcfdfcf40fd33f43fd
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfe3ffbffe3cfbf3effc8c3ef0f8cfe
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 20537541377
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f4ff3dffcf7f03dfcfc4303d0fcf40cf1fc0c400f1fcf3000300cf30f3cc3c0c4f3f1
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffc3f8f0ff3fcf80f3e0fcfbff3efc0c8f3fdfcff4fcfd033f43cfdff3f4303e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 20537541397
noncomputable def c487tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6ddb7000ef854be5b7000ef8546ddb784e13834be5b784e13834036f984e138346ddb73be13834be5b73be138340000000000180000003be131800000084e13180036f93be13834
noncomputable def c487tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x9c2696956ddb700000a9d000009c2632810000000009695000007c269695001b70000028100000000032810000d84e1385cbb6f500000281cb6f500000281000007c263281
noncomputable def c487tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 55835555932) c487tlll c487tllr
noncomputable def c487tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6ddb784e1b6adbe5b784e1b6ad6ddb73be1b6adbe5b73be1b6ad036f93be1b6ad6ddb7000fb6adbe5b7000fb6ad0000d00000ba50000d3be13ba50000d84e13ba5036f9000fb6ad
noncomputable def c487tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1b701df0ccd6ddb784e135c1be5b784e135c1036f984e135c16ddb73be135c1be5b73be135c16ddb7000ef5c1be5b7000ef5c1036f9000ef5c1036f93be135c1
noncomputable def c487tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 60445304141485) c487tlrl c487tlrr
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3348798885595805) c487tll c487tlr
noncomputable def c487trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6df2d7c270bedbb6ed9c270bed6df2d01df0bedbb6ed7c270bedcb6ed7c270bed6df2d00007bedbb6ed01df0bed001b79c270ccdbb6ed00007bedcb6ed00007bedcb6ed01df0bed
noncomputable def c487trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xbb6eb01df0dcecb6eb01df0dcebb6eb00007dbecb6eb00007dbe6df2b00007dbe000050000048e000053be1348e6df2d9c270bed6dea500000382036e5000003820000584e1348e
noncomputable def c487trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3578831363836909) c487trll c487trlr
noncomputable def c487trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1df09b7000009c2709b7bb6f500007797cb6f500007797001b700007797bb6eb9c270dcecb6eb9c270dcebb6eb7c270dcecb6eb7c270dce6df2b7c270dce6df2b9c270dce
noncomputable def c487trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1b79c2709e7cb6ed9c2709df6df2d9c2709df001b77c2709e7cb6ed7c2709df6df2d7c2709dfcb6ed01df09df6df2d01df09dfbb6ed7c2709dfbb6ed9c2709df
noncomputable def c487trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3297353798715871) c487trrl c487trrr
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1934225668246990) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1887573576909) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x84e133be139c2707c27001df0000ef0000700000), (unpackWindows 11 4 5 0x36f9be5b76ddb7001b7cb6f5bb6f56df2dcb6edbb6ed0000d00000), c487t⟩
theorem c487tlll_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tlll.values = true := by
  decide +kernel
theorem c487tllr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tllr.values = true := by
  decide +kernel
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 55835555932) c487tlll c487tllr (by decide +kernel) c487tlll_closed c487tllr_closed
theorem c487tlrl_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tlrl.values = true := by
  decide +kernel
theorem c487tlrr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tlrr.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 60445304141485) c487tlrl c487tlrr (by decide +kernel) c487tlrl_closed c487tlrr_closed
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3348798885595805) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trll_closed : every (GhostNGram.checkLocal c487M c487S 3) c487trll.values = true := by
  decide +kernel
theorem c487trlr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487trlr.values = true := by
  decide +kernel
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 3) c487trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3578831363836909) c487trll c487trlr (by decide +kernel) c487trll_closed c487trlr_closed
theorem c487trrl_closed : every (GhostNGram.checkLocal c487M c487S 3) c487trrl.values = true := by
  decide +kernel
theorem c487trrr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487trrr.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3297353798715871) c487trrl c487trrr (by decide +kernel) c487trrl_closed c487trrr_closed
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1934225668246990) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 3) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1887573576909) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 20537541577
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f433fd003f4303dfc0f4f0fd003c4f031fc0c4f3fc000c033fcfcff00ff1
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff3fff80ffe0fffbfffe0c0fbfffdfc0c83ffdfcff40ffd3fff433fe
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 20537541597
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5e6a0000a040db8000281caf203be35000680ef8dc001b38ce371b7cbe338accaf338ce2b00004e33180000000006000003e33180caf2f8ce2b1b7cce338ac
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32bc80ef5c56df203bd714006ce33ba55e56001f2f6f958007cbdcaf20002a740068000ba50001198ca040000009695000119a5a54006be33ba5
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x335280003826dca0000e09795c671ccdbe5719c73340dbc671ccd5e5677c7336f959df1ccd6df2f8cd7172bcce335c56df338cd7140db9df1ccd
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f95c6719e7036f19c679d7959df19e7be5677c679d795c6719e7036e001de5c0001df19b7000af8cd238002ce3348e5e6a001de5c00046719b7
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486639142341) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x138cdf19c6713be203bc0038000), (unpackWindows 8 3 5 0x6df395e40dbaf35001b7cad7958000), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486639142341) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 23097541217
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d00c3c3103c7c3d
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fccfefff7c3230f83fe
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 24761541217
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff40fd3cf7f3d33f4c3df3c7ff1fcc40300cc3c3103c7c3d
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe0f0fcfffcfbc3e3cfbff2fccbcf230fbcfe
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 25401541217
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfd03c43f100c03f0f0c4c3d
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33f8ffefff7c3230f83f3
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 2615477577
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f4ccfd003f40cf1333c4c0fd003c4c33c300c4c03c000c0033000cf0c0f1
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0ccfb333ecc03f3cc20c0f80cc20c30b30c20f30b303e
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180
