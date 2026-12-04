import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part172
noncomputable def c311M : Machine 4 := unpackMachine4 24089541217
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf7c3d0cf403d3fc7ff130f7cf103c4cf1f0c40300fc0c310cc43f1
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33ffcffff383ce3f383f33338c0ef0383f2f0c8cf23fcbcce
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 24729541217
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf0effc8c0e0f0ff3200f7c323cc40300cc0c3103c7cf2
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 25369541217
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f433d00f4ff1ffc4c3df3c40f133c4c3100c03f0f0c43f1
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc3f333fc3ff3f38ccef338c0efcf7c32f03bfce
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 8279149217
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc0200c00f100f4c0e
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 21079149217
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fccce3308c0ec00c3fd00f433d03c403003c0cf00fc4c02
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 2327149217
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccec0cccc2cff4c02303b33dc0f433dc3c403033c00f100f43fd
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 15127149217
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d00f703d0cf40f100c0c3033c30f1
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3038ccec0ccc02c3f43fdcff4cc2
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 8919149217
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33038c023c080f100c033000f4f0e
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 21719149217
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300803d0cf43fd3fc00f100c0cf00fc03f1
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff3f3b0333f08c0e3338cf3
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 1048749337
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc0e3c3bf3330c80f100f4ccc00c030c3f30f32
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 1048749377
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33c38c0e0c3bc3330c80f100f4fcc00c0ccc00c4f32
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 2456749217
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d33c7cf100c303003c403d
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cccef33bc33f3c8c0e30cbc3233cbc0e
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 15256749217
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433d3cf7f3d00f4c3d00c3c3003c7c3d
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcccef33bc33f3c8c0e30cbc3233cbc0e
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 151477277
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c700c00c30300033031
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03303bc0e300c002c0f4c3df0f4c02
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 151477377
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0c00c00020c00b3002300c400f1000c0000c30030003d
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 151477397
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc03303b03d3008003c3c703103c700c00c000c00c403d
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 151477557
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0e300cc02c0f4c3df0f4c0e
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 151477577
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f4cc3d000f40cf1333c4c03d003c4c33c300c4c03c000c0033000cf0c0f1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303ccc0c30030cc3b330ecc00f3cc20c0380cc20c30b30c20f30b300e
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 151477597
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3300cc0230380c300f40f1c3c703c00c003cc0c703d
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 23192277217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc03330cc0e33f4c32333833d00f703d03c4030f0c3031c3c733d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 24472277217
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd30c8cfd03f70fd0ff70f100f703100c3c3003c703d
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffcfffc3fccff0ffcc3ff0ff3c3300c3c33f0c0ff
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 153077377
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33d00fc4003d300f4cccc300c4c0cc000c00cf00333000f1
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30f3cc3cc00c30c3cc30c30ce0f33b333200cc833320c0383003
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 153077397
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03300cc32303830300f40f1c3c70cc00c00ccc0c703d
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 153077557
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f43f1cfc4ff1c0c40f100c00fcc3f30f1
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cccef338c03fcf4c320cf733d3cf4c0e
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 1433397217
noncomputable def c335tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1cccc4f331003c7c031000c0c030300c43331
noncomputable def c335tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcf7cf3d0fcf40f3d000f4303dcc0f4cf3d
noncomputable def c335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c335tll c335tlr
noncomputable def c335trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0338f00e3033bf0f2f03f730323c3c8300e
noncomputable def c335trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03f33c33cf0cf003ccf38f3ce0c00c33c3
noncomputable def c335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c335trl c335trr
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c335t⟩
theorem c335tll_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tll.values = true := by
  decide +kernel
theorem c335tlr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tlr.values = true := by
  decide +kernel
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c335tll c335tlr (by decide +kernel) c335tll_closed c335tlr_closed
theorem c335trl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335trl.values = true := by
  decide +kernel
theorem c335trr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335trr.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c335trl c335trr (by decide +kernel) c335trl_closed c335trr_closed
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 14233397217
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fdcc3f4cf3d000f40f3d303f43331cccc7f030000c0f030300c400f1
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0ff33c30c00c33c3cc0fcc0ce0cf38f0f2fc3f730320c03b33ce
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 2777077217
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cccfcff7032303803dc0f40f100c0cf0c3c43fd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 15577077217
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff00ccff303bffdc0c8c030ff403df0f7cf000c0cf003c4ffd
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 16857077217
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4c3df0f40f100c0cf0f3c003d
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ffc0efff70323038c03
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 18137077217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff300f032303bc033ff403d0ff7cf000c0cf003c7ffd
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 21977077217
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc0c8c0e300c03d00c0cf003c43fd
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 408277577
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7f3c0cc40f1f0f033c00c003c30f0f3c
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc33338c033c0cf0e03c8cf230380ce
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 408437577
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3d30f40f100f7c3dfcf033c3cf0c3c00c003cf0f0331
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf03300fc03fc0c0ce3338c0e03c8cf23c3bcce
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 23576277217
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc323cc8cfd00f433d3ff7ff000c7f3000c3c30f3c00f1
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f330cfc3fcfcfce300cf0e303830e3338f03
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 24856277217
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c403d33f4ff000c3c3033c0031
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff0fccff0ffcc030cc800e30383c3
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 8406517357
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f4c0e30cc0f100c3c30303003d
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 10966517217
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc0e30cc03d00c3c3003c4cfd
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 21206517357
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403d30f7c3d3333ccc00c3c30f0300f1
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3ccc0efcf4cfdf3f4c33
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 23766517237
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d00f4c3df0f40f133c7c3000c3030f033cf1
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f0fcc33f0cccf3f038cce33f7cfd303bcce
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 23766517337
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc3f3338cfd3038c3300f7c0c03c400c00c3c30303033d
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 23766517357
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d03c403d00c3c30f030c3d
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cfccef3f4c0e3338c33
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 23766517377
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f3038cce30cc03d0cf7c0c00c3c3003c4cfd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 23766517437
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf40f100c3c30f0f003d
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cfccef3f4c0e3338c33
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 23766517497
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cf4f3dfcf40f100c3c30f0f003d
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc333038ccef33bc33
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 23766517537
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3333ccff33038cce00f433d33f4fce
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 23766517557
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f3038cce30cc03d0cf7c3c00c3c3003c4cfd
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 23766517577
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f3038cce30cc03d0cf7c3c00c3c3003c4cfd
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 25046517257
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ef3f73fdc3f403dc0f4cfd03c4fccff30ccc00c3c30f3330f1
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcff30fcf3f3ffcf0ff
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 25046517457
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7c3d33f7cfd3ff00f100c3c3033f003d
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30cfc330fcccff
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 791477337
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03df008c0ef033c3100c000c30300f1
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 791477377
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c40f100f7c0c00c000c3030031
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e30cc00e0008c02f008c0e
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 791477577
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313cf3f3cf0c7c3c00c033030f033c
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3d03c7cf100f7c3d
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c362tll c362tlr
noncomputable def c362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bc0e3c3bcc2fc080c23308c0e
noncomputable def c362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cfc33333bcce30ccf33
noncomputable def c362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c362trl c362trr
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362trl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trl.values = true := by
  decide +kernel
theorem c362trr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trr.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c362trl c362trr (by decide +kernel) c362trl_closed c362trr_closed
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 23832277217
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433d3cf7f3d03c403d00c3c30f0c7c3d
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cfccef0c8c0e3338c33
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 25112277217
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd3ff40f100c3c30f0c403d
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30cc3f3f0ffcff
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 793077337
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff31003c4fc313ff30f0313ccc4f0cc3f330330c000c00c0c0fc30f3cc
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc3c33fffc8300e0f03bf0f2ff3cbf332fc0cbfc32ffccbf3f2
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 793077357
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccc0efcf7c3230cc33d00f7c3df0c40303333ccc03c4f3d
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 793077377
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3d0f0f4f03dfc3c4003dfc0f7f031003c7f0cc000c0f0cc3c0c4f0f1
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff3330c0cff0330cccc330e3cc38300eff0f7f032fc03bf30e
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 793397217
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfcce3038cce30cff3d0cf4f3d00f4030f0c40f1f0f7c32
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 855477337
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfc0230380f100c000c303003d
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 855477377
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038c33300bc0200380f100f4c0c00c000c00c4002
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 855477537
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d03c4ffcfff03f1f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3f0cffce30cccf3f33bc0e333bc023cf7f3d3038fce
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 855477577
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c020cc40f100f433c00c033030f0f3c
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0ce30ccc0e0308cc2f308f0e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 23896277217
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433d3cf7f3d00f4c3d00c3c3003c7c3d
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3333cfcf3333bccef0c8c0ef038c33
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 25176277217
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcce303bc0ef3f7f3d33f7c320cf4c3df0f40f100c3c3000f4f3d
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffff3f0ffcff0fcccf3f3ccc333f3bfcef0ccff3
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 857077337
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf33303bcf2ffc8f0ef0c80f100f4ccc00c030c3f33f32
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 857077377
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7fcc00c40f13333ccc00c00f00330fcc
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230cbc320cc8f3d30f7c3d0cf7f3d
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce3c3bf0e333bc0ef3cbff2303830e
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf33ff38c33f0cff33
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 857077537
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3d30f43f100f7c3dfff03fc3ff0cfc00c03f0f3f00f1
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf330cfc33f3cfcce3f3bc0ef0c8c0e333bfce
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 857077577
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c323cf7f3df0f403d30f433d03c43fc0cc4cfc00c03f0f3f03f1
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3f0cffce30cccf30f38ccef338c0e0fc8ff2f038fce
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 1046837357
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33f308c0ec0f70f100f4cc2fcc73313cc70cc00c00cc0cc40f1
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1048277357
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf100f4fccff303313333ccc00c3c0c03303cc
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf33fc8c0e0cf4f3d33c8c33
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1046837377
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330c08c0e03c4030033003d
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1048437377
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c43ccc3f330f0cc000c000cc0c3300ccc
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f4303d3c0f4fcf10c3c4f0f10f3c4003d
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c382tll c382tlr
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcccc33333ccccf033fcc383033fc0cc330efc038030e0c038fc3d00cc833323c038f30e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 11286517437
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfd3038c3303f00f100c3c3030f003d
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 24086517437
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c403d0ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f0ffcce30cccf3f3f4c0e3cf7f3d33f4cce
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1048277577
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf100f4ffcfff033133f3cfc00c3c3c03f03fc
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfce30cccf33038cce33c83f23fc83ce
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1174677257
noncomputable def c386tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc70f31c0cc4c331f0cc7c0ccc00c4c00c000c0c030303300331
noncomputable def c386tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f4303d0c3c730f1000f7ff31003c73f31f3cc43f313fcc700f1
noncomputable def c386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c386tll c386tlr
noncomputable def c386trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf08300e0cf0b33c23cf0830020c308c33d00cf7033df0cf730c2
noncomputable def c386trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cf30f3f0f3830333c0cc03cec0f3830ce0033b00cecc338c3ce
noncomputable def c386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c386trl c386trr
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c386t⟩
theorem c386tll_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tll.values = true := by
  decide +kernel
theorem c386tlr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlr.values = true := by
  decide +kernel
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c386tll c386tlr (by decide +kernel) c386tll_closed c386tlr_closed
theorem c386trl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trl.values = true := by
  decide +kernel
theorem c386trr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trr.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c386trl c386trr (by decide +kernel) c386trl_closed c386trr_closed
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1174677297
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7f3103c70f10cc733100c000cc030f31
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33033b0ce00cfcc2030b0c23308c0e
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 1174677497
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0cec33bcc2c0f4cc2303b0f1fcc40f1ccc4030c0f03313cc403d
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1174837217
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33033b0cef30b03d3308c0ec3c7f3103c733100c03313cc403d
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 2455157217
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f0ce30ccc0e330bcc2033803d03c70f13cc40300cc7331fcc703d
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 15255157217
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fd03c70f100f73313cc7c3000c0c300cc7f31
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ff0ce30cf03ff308c0e33f7cfd33080ce
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 1176277237
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ccff330ccf3303ccc033c0c00c303000300cc
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7cf100f703d03c70f1ccc4f31fcc4cf1
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec33bff2303bc0e33cbcf2ccf4f3dfcf4ff2
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf33f3bfcef3383cecf38c33
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1176277297
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303330cfcf230380ce03c403d00c3c0c0cc4cf2
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1176277337
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce30cc03d33c8c0ef03033100c000c30300f1
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 1176277357
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d33c803d30f433dff3033100c3c0cf3300f1
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf30f38fce30380ce3338c33
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1176277377
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333c8c0e03380f100c3c0c0cc403d
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1176277537
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff033133f3cfc00c03f0f0f03fc
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce3f38c3330380ce0cf4cf23fc8cce
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1176277577
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c403d0cf7ffc00c3c3cf3f0331
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc3333cc3ce30380ce3338fce
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 15256757217
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3f33c8c0e033803d33f433100c3c3003c7cfd
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 11480277217
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4c3200f4cfd0ff7cf000c7f3000c3c3033c00f1
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0ffc3c0cf3c38c333cc8c0e0c38f33
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 150709297
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc430ccc30031c3c000c00c3030ccc300c
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d33c7cf1fcc40f1c3c4ff1
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2fcf4c020cf733d3cf4f02
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcce000c303033b0cef038f0efc38cce
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 470709297
noncomputable def c402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30310cc430ccc30031c3c000c00c3030ccc300c
noncomputable def c402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4ff1ffc403dc3c4cf13cc7f3103c7cf1
noncomputable def c402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c402tll c402tlr
noncomputable def c402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc2f308f02030b0c23cf7f3df0f433dccf4c02
noncomputable def c402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcce000c303033b0cef038f0efc38cce
noncomputable def c402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c402trl c402trr
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c402t⟩
theorem c402tll_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tll.values = true := by
  decide +kernel
theorem c402tlr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tlr.values = true := by
  decide +kernel
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c402tll c402tlr (by decide +kernel) c402tll_closed c402tlr_closed
theorem c402trl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402trl.values = true := by
  decide +kernel
theorem c402trr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402trr.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c402trl c402trr (by decide +kernel) c402trl_closed c402trr_closed
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 790709297
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc430ccc30c31c3c000c00c3030ccc300c
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d33c7cf1fcc40f1c3c4ff1
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2fcf7c020cf733d3cf7f02
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcce00cc333033b0cef038f0efc38cce
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 854709297
noncomputable def c404tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc430ccc30331c3c000c00c3030ccc300c
noncomputable def c404tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d33c7cf1fcc40f1c3c4ff1
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c404tll c404tlr
noncomputable def c404trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2fcf4c020cf733d3cf4f02
noncomputable def c404trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcce00cc333033b0cef038f0efc38cce
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c404t⟩
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tll.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tlr.values = true := by
  decide +kernel
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trl.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trr.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1046709297
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d03c43f100f400c00c00f00fc030c
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccfce3038f0e3338033
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 86709497
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc433cccf0331c3c003c00c3030ccc303c
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3fc7ff100f4cf1fcc40f1c3c7cf1
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b0c2330bcc23cf7f3df0f433dccf40c2
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3f338c033c0f0ce3c3bf0e0338cce
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 150709497
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc433cccf3031c3c003c00c3030ccc303c
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d33c7cf1fcc40f1c3c4ff1
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2fcf4c020cf733d3cf4f02
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330fcce300cf03033b0cef038f0efc38cce
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 214709497
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e300f0c2c0080c2330b0f100f703c00c003c03c703d
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 534709497
noncomputable def c409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c310cc7031ccf003130c403cc0f333000c3030c3c033c
noncomputable def c409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dffc403dc0f4cf1f3c40f13cc7f31c3c4ff1
noncomputable def c409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c409tll c409tlr
noncomputable def c409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec038cc2030b0c2f30bc023c0bf3dccf4f3d300bf02
noncomputable def c409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc3333bcce300ff0e033b30ef03830e3c3b0ce
noncomputable def c409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c409trl c409trr
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tll_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tll.values = true := by
  decide +kernel
theorem c409tlr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tlr.values = true := by
  decide +kernel
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c409tll c409tlr (by decide +kernel) c409tll_closed c409tlr_closed
theorem c409trl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trl.values = true := by
  decide +kernel
theorem c409trr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trr.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c409trl c409trr (by decide +kernel) c409trl_closed c409trr_closed
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 790709497
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc433cccf3c31c3c003c00c3030ccc303c
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d33c7cf1fcc40f1c3c4ff1
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2fcf7c020cf733d3cf7f02
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcce30ccf33033b0cef038f0efc38cce
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 854709497
noncomputable def c411tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc433cccf0331c3c003c00c3030ccc303c
noncomputable def c411tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d33c7cf1fcc40f1c3c4ff1
noncomputable def c411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c411tll c411tlr
noncomputable def c411trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2fcf7c020cf733d3cf7f02
noncomputable def c411trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcce30ccf33033b0cef038f0efc38cce
noncomputable def c411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c411trl c411trr
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c411t⟩
theorem c411tll_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tll.values = true := by
  decide +kernel
theorem c411tlr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlr.values = true := by
  decide +kernel
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c411tll c411tlr (by decide +kernel) c411tll_closed c411tlr_closed
theorem c411trl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trl.values = true := by
  decide +kernel
theorem c411trr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trr.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c411trl c411trr (by decide +kernel) c411trl_closed c411trr_closed
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1174709497
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c003cc0f3331
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330380cec338cc2c0f40c2c30bcc2
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 2647189217
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f303b0c2330b003300803dc0f40f100c0031c3c40c2
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 3287189217
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02030b03d03f70fd03c70f100c0c3000c403d
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c00fc03c0cf3f08c0e33083c2cf0b033
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 4567189217
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02030b0fdc0f40fd00080f1c3c403100c0c30c0c403d
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfc0cc00fc03c00e303b3c233083c23f08033
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 5847189217
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c2303803300f40fd00c0c3003c40c2
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 9047189217
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c0031c0c7c31
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f303b003003ccc2f0080c2c30bcc2
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 9687189217
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f703d03f70f1fcc40f100f7331f0c4331c0c403030c003130c4f31
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc03c0cfc0cffc2303800fcf0bcc20f0b0c2f0080c23308fc2
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 14103189237
noncomputable def c419tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc00f0c3c033000c303030c3330
noncomputable def c419tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc3300ccfc0ff00030c0c
noncomputable def c419tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c419tlll c419tllr
noncomputable def c419tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc73ccc330ccc0f30fcc
noncomputable def c419tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4ff1ffc43f1c3c4cf1f3c73f1
noncomputable def c419tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c419tlrl c419tlrr
noncomputable def c419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c419tll c419tlr
noncomputable def c419trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdfcf40fdc3f733d30f7c3d0cf4f3d
noncomputable def c419trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0b3c23f0bcc2030b0c233083c2
noncomputable def c419trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c419trll c419trlr
noncomputable def c419trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f38ccef3380cef038f0efc3b0ce
noncomputable def c419trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c419trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c419trrl c419trrr
noncomputable def c419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c419trl c419trr
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c419t⟩
theorem c419tlll_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tlll.values = true := by
  decide +kernel
theorem c419tllr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tllr.values = true := by
  decide +kernel
theorem c419tll_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c419tlll c419tllr (by decide +kernel) c419tlll_closed c419tllr_closed
theorem c419tlrl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tlrl.values = true := by
  decide +kernel
theorem c419tlrr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tlrr.values = true := by
  decide +kernel
theorem c419tlr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c419tlrl c419tlrr (by decide +kernel) c419tlrl_closed c419tlrr_closed
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c419tll c419tlr (by decide +kernel) c419tll_closed c419tlr_closed
theorem c419trll_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trll.values = true := by
  decide +kernel
theorem c419trlr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trlr.values = true := by
  decide +kernel
theorem c419trl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c419trll c419trlr (by decide +kernel) c419trll_closed c419trlr_closed
theorem c419trrl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trrl.values = true := by
  decide +kernel
theorem c419trrr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trrr.values = true := by
  decide +kernel
theorem c419trr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c419trrl c419trrr (by decide +kernel) c419trrl_closed c419trrr_closed
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c419trl c419trr (by decide +kernel) c419trl_closed c419trr_closed
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 14103189437
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfcf0cfcf0f3ff030f0f3cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdfcf40fdccf703d0cf4f3dc3c7f3103c7331fff03313cc403d
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0eff08c0ecf0bcc20f08fc2c30bffd030b3fdf3f43fd3ff4cc2
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff03f0cfc0ffff3b3ce3f3bccec338cce0f3803f
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 14103189577
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f40c2c0f70f100f40fdfcc73313cc4c3c00c0c300cc40f1
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f033b0cec0fcfc2ff083c2330bcc2cf08c0e
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 15447189217
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc00c03ff30b0c23308c0ef00803dc0f40f100c0c31c3c40c2
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 16087189217
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0203f70fdc0f70f100f4c3dfcc73313cc4c3100c0c300cc40f1
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ffc0cc0cec33803fff0b3c23f0bcc2c308cc20f08c0e
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 16727189217
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcc0ec308cc2c00f03d300b0f100c00f100f40c2
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 17367189217
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080fdc3f4c02c3c403d00c0c3003c703d
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff3f08c0e33083c2cf0b033
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 18007189217
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303dcc0f730f1003c430f1000f733313ccc40331000c0c0300ccc7f331
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03ff00ff3003f03383003000fcf00e0033bf0c20c308f0c20c038c0ce
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 151989217
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303830300f403003c40c2
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 1559989217
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0c200c00f100f4c0e
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 8471989217
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f03383333c38c0ef03bf0e030803d30f40f100c033133c4cc2
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 21271989217
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0fc403d30f40f100c00f00cc4cf1
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0338cce0cccf0e3308c0ef03bf0e
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 2199989217
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f7ff10fc4ff100f4cf10cc40f103c0030c0c3330c3c3cf1
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ff03c30f0cccccef338cf3fc3bc0e3c38cc2fcf40c230380ce
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 14999989217
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffd000f40f3d3c3f7fff0000c3f030fcfc000f1
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f0c3cc3cf33c0fc3fce03308300e0cf380333
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 88309297
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec00ccf203cb0f2f3cb0f100f7c0c00c0c0c03c703d
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 1112309297
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3dffc7cf13fc403d03c7f0c0cc7c0c00c0c0c3c30cf1
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf0f3f3380ce333b0333c38c0ef0380f23cf7f3d33cbf0e
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 88309497
noncomputable def c435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c0cc7c3cccf0f3cc3c303c00c3030ccc0c3c
noncomputable def c435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4ff1ffc403dc3c4cf13cc7f3103c7cf1
noncomputable def c435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c435tll c435tlr
noncomputable def c435trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e3c38cf2f3c8c0efcf40f20cf733d3cf70f2
noncomputable def c435trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3f338c03033b0ce333bc03
noncomputable def c435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c435trl c435trr
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c435t⟩
theorem c435tll_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tll.values = true := by
  decide +kernel
theorem c435tlr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tlr.values = true := by
  decide +kernel
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c435tll c435tlr (by decide +kernel) c435tll_closed c435tlr_closed
theorem c435trl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trl.values = true := by
  decide +kernel
theorem c435trr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trr.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c435trl c435trr (by decide +kernel) c435trl_closed c435trr_closed
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 472309497
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf40f100f4c3d3cf3f3c00c0c3cf0f0331
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cccef33bc033038f0efcf40f233c80ce
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 536309497
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e03c403030f003d
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 792309497
noncomputable def c438tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x331003c43f3c3fcf3f0313c0f0333c000c3f0300c0f0f33c
noncomputable def c438tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f43f3d3fcf7ff3d3ccf7f33dfc0f4033d0ccf40f3d
noncomputable def c438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c438tll c438tlr
noncomputable def c438trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce3f338f0cefc3380cce033c83cf2fc0c800f20c3c8300e
noncomputable def c438trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcff0f33f3cffcf33c0cff0330cf38f3cefcf38f0f3
noncomputable def c438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261326) c438trl c438trr
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c438t⟩
theorem c438tll_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tll.values = true := by
  decide +kernel
theorem c438tlr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tlr.values = true := by
  decide +kernel
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c438tll c438tlr (by decide +kernel) c438tll_closed c438tlr_closed
theorem c438trl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trl.values = true := by
  decide +kernel
theorem c438trr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438trr.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261326) c438trl c438trr (by decide +kernel) c438trl_closed c438trr_closed
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 856309497
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d37400001c0856d30d451f7515b4d45147dd4000551f3176d1d37400035c7400070d780b4d15b4c00d47dd4000080b6050100000000314040000317405010001c00084cf00000000003004dd1c00000c00015b0d78132c0056d47cc4d70000000020f15
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x15b4c00d7760c56d30d47dd3315b4d451f74cdb4dd5145147e6d37400d451f9b4dd0d45147e0074c0000748c00055e02db620056d451f3139b4dd0000d45e00015f3176d0800050000080e00001f317405800005e02d81e0056c351f313801d30035e076
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8636162) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x35e05147c351f7cc5c00d75145035140035147cc5e02c00080000c0000), (unpackWindows 7 3 6 0x74dd0056c56d30074c0007000140000), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8636162) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1176309497
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33f38f0e333bc3303c803d0cf4f3c00c0c3c03c4c0e
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 1304789217
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f433d00f4ff1ffc4c3d33c433103c733000c3030c3c3cf1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303cccef33bc0ffc3bc0e3c38cf2fcf40f230380ce
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 2648789217
noncomputable def c442tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfb8014dac9dee00536b2615b8003ca101e00002aa77b8000aab90000000ca04000000a69500000000602a740000180add000006021538003ca1
noncomputable def c442tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa9f20001438f0a800038200000534e08002800050edee0a6c9b56153800a6e5dee00539b5407829b26d53ee0a6c9b5615b800a6e5
noncomputable def c442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1080185644757) c442tll c442tlr
noncomputable def c442trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ef6d93770b7bda9cddc2000ed93770807db64ddc2dc2a0029cd807da9cddc23c2a053647b70a814d91edc2a0002ea8fbda9cddc2
noncomputable def c442trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdef6a6ca0df7bd814e83701f6a6ca0dcfbda9b2837856e000100c003800a8373c2a053657b70a814d95e854e000100cfbd814e837
noncomputable def c442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830496681410) c442trl c442trr
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2988357715214) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x29b2029c05340050000), (unpackWindows 12 3 5 0xdef67dec07dc2b7dc2a78577b81f7001e10a9c0038000), c442t⟩
theorem c442tll_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tll.values = true := by
  decide +kernel
theorem c442tlr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tlr.values = true := by
  decide +kernel
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1080185644757) c442tll c442tlr (by decide +kernel) c442tll_closed c442tlr_closed
theorem c442trl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trl.values = true := by
  decide +kernel
theorem c442trr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trr.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830496681410) c442trl c442trr (by decide +kernel) c442trl_closed c442trr_closed
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2988357715214) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 3288789217
noncomputable def c443tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33980077ac93e600029b573980000aa9ce60000eae4f980077ac900000029a561538003ba500000000602a7480001800000000ca040780000aa9
noncomputable def c443tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcc2a000143b30a800038200000534e08002800050e3e603bc9b573980ef26d53e6001b9b57398006e6d501e03bc9b54f0a8000382
noncomputable def c443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3545495545557) c443tll c443tlr
noncomputable def c443trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e73793730b39c8dcdcc2000f793730807cde4dcc2ce72053730807c8dcdcc2cc2a01de47807c814dcc23e720537308f9c8dcdcc2
noncomputable def c443trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce723bca0df39c806e83701f23bca0dcf9c8ef28373e72002a0df39c800a837cc2a000dd7a1538000483000e002a0dcf9c806e837
noncomputable def c443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546802347202) c443trl c443trr
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033611213086) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3b8ef200dc00280018000), (unpackWindows 11 3 5 0x19ce4f9c80f9cc2a78573981f3001e10a9c0038000), c443t⟩
theorem c443tll_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tll.values = true := by
  decide +kernel
theorem c443tlr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tlr.values = true := by
  decide +kernel
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3545495545557) c443tll c443tlr (by decide +kernel) c443tll_closed c443tlr_closed
theorem c443trl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443trl.values = true := by
  decide +kernel
theorem c443trr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443trr.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546802347202) c443trl c443trr (by decide +kernel) c443trl_closed c443trr_closed
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033611213086) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 3928789217
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f4c032000f430f1cc3c4303dfccc733313ccc40331000c0c0300ccc400f1
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03f30033033bc0ce0c03c300e3c038f0f2003c830f2fc3c800ce
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part172
