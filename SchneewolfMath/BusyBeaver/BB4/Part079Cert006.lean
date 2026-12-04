import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c484M : Machine 4 := unpackMachine4 4591183207
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ff1ffc4c3dc0c43f10003c0000c73f1
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3feffcb03ec3fb3f233cbcf20fc8ff2
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3ffbffe30cfc0f
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 4597583207
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf103cc40cf1cff000fc00ff0000310cf003cc0cf30030c000000f000cc30333c0
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2303f4cf3d003f4c03230cf7303d00cf733f100fc433f10c0f40f3d
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff8cffe00ff8c0fe333f8c3fe30cf8cff2300f8c3f2333c803f203fc8cf3e
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3f3fcf0cf3c3ccfcf33f33cf0c33c3f0fcfc3c330f0c03f300fccc3f30cf
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 4600783207
noncomputable def c486tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4cf10003c0000c7cf1
noncomputable def c486tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c486tll c486tlr
noncomputable def c486trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffbff2c0fb0fe0fcb3f2c3c8cf2f3c8ff2
noncomputable def c486trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3ffbffe30cfc0f
noncomputable def c486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c486trl c486trr
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486tll_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tll.values = true := by
  decide +kernel
theorem c486tlr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tlr.values = true := by
  decide +kernel
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c486tll c486tlr (by decide +kernel) c486tll_closed c486tlr_closed
theorem c486trl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trl.values = true := by
  decide +kernel
theorem c486trr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trr.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c486trl c486trr (by decide +kernel) c486trl_closed c486trr_closed
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 4603983207
noncomputable def c487tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ff1ffc4c3dc0c43f10003c0000c73f1
noncomputable def c487tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c487tll c487tlr
noncomputable def c487trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3feffcb03ec3fb3f233cbcf20fc8ff2
noncomputable def c487trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3ffbffe30cfc0f
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tll.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tlr.values = true := by
  decide +kernel
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trl.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trr.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 4568791207
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2303c8303dcc0f4c03200cc4333100000f000000c73331
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f03338ccce333c800ce3033b3033
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 4575191207
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c800f20ccf7303d00cf7333d000c43cc03f30030c000000f0003c300303d
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c3333ccccf300fcc0cc0cce3333800ce033c8ccf2303380333
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 4597591207
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b16000b2957658002ca5ec162cd7560000000228100019aea674f05804fd58ec16013f562cb48000100000000004018b48000100000e2cd74c0f058b35d58
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82ec0166ab8003bf53ec201d8000162a0bb000058a01d80166abbbd866ba9ad00000114e0807866ba9ad3f6027ea6b7bd809fa9ad3f619aea6b40005753382
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32222718381) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3f602cd57abbd80b355ea3f60013d7abbd8004f5ea01e02cd57a8fded753ec2ef7b5d4fb08003d753ec23f7afd4fb0bbdebf53ec201fb5d4fb0a0bb00027e6
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c160166d5fb058059b5701fb9aea13cfdee6ba84fef7b9aea13cfde89fa84fef7a27ea13fb058002b3f5d96000120c003800261701fa27ea13c003e6ba84f
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015088678019) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34023489218) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae84fd0059166a013c0010000), (unpackWindows 14 3 5 0x3bde9fbd01fb05dbbd81fb001e003b1765f60b3c16762c0038000), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32222718381) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015088678019) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34023489218) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 4600791207
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4cf10003c0000c7cf1
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0c80f2c3c8ffdf0f43fdcff7ffd
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c491tll c491tlr
noncomputable def c491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb0fe33fbcfeffcb03e0fcb3f23fc80fe
noncomputable def c491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3ffbffe30cfc0f
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trl.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trr.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 4603991207
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff2f3cb0f233c83f2c0c8c3df0f40310003c00c0c40f2
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 4549599207
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03203cb0f2c0c4c3d0003c0000c7c3d
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc0f003b00e30cfc0f
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 4552799207
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03203cb0f2c0c4c3d0003c0000c7c3d
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc0f003b00e30cfc0f
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 4555999207
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8032c0c80f2c0c4c3d0003c0000c7c3d
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf30ccc0ff3c800ec03bc0f
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 4568799207
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf20c3cb303d300cbc032300c7c03100000f000000c4303d
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033cf00ffc03c00cfc003b30333c3cbf0f200038300f
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 4571999207
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0c8c32f0c8c3df0f40310003c00c0c4032
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0f033f0cf30cfc33f3c800ec038c0f
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 4584799207
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cbc3dc0c80f2c0c4c310003c0000c4c3d
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0f033f0cfc3f8c3300fb03e03f8c0f
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 4587999207
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb03230c80f2c0c4c3d0003c0000c7c3d
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff0ccc0f00fb03e30cfc0f
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 4591199207
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03203cb0f2c0c4c3d0003c0000c7c3d
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc0f00fb03e30cfc0f
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 4603999207
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03203cb0f2c0c4c3d0003c0000c7c3d
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc0f00fb03e30cfc0f
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 4613447547
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c73fc00c703103f30fc000003cc0f03fc
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cbff1c0c80f20fc73f1c3c4cf1f3c4ff1
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3b0ce333bcce3fcbff2f3c83f2cfcb00e
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3f3bfce30cfc0f
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 4616695207
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330330c03c30ce300c800f2cc338f031000373000000003000000c4c00d
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 4616775207
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33d3c0c40331300f43cc0cf30330c00000030c0033000031
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30330c03f300f333c830ce003c8c0f2033cb30ce
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 4629447227
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2f0cc4033130cc4c032000c4c30cf0c3300c00000000c000c30f031
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3f300fcc0cc300f0cc3ffcf20c33b3cf2033c83cf23f3cb30ce
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 4629447267
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c7031f0c4f0c000030ccc33f0c
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303cccec3c8cf2f3cbcce
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 4629447367
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x50453823f5f7d36fa4000004538282f2dbe9b240004a8228182f25be9b24fd78005be982d20000a0400396fa974000edbea5d007800ba92c000000004000006a5410001e1a6ea4b00000002281
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1fba6e9f2cf05df52cd3000f2a0a05cf058000483000e000a05c07e80ba7cb000edd4bb0807ee9b7d3e000e5d4bb08f058005d2601e1a9516280005f52a1e01fa02df4f8f05df4dd66
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212256138) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x36fa2df5a6e805d69b7016fa952fa95f4d000b2a080010000), (unpackWindows 5 3 5 0xfd01e0782c0038000), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212256138) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 4629447467
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c7031f0c4f3c000033cccf3f3c
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303cccec3c8cf2f3cbcce
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 4629447567
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f2033c8c032003c8c0f2f0cf0003100000033c30cf0f031
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3c300fcc03c330f0c33b30cecf3c8fcf2ff3cb3033
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 4632655207
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2f0c34030d30c34c03230cc4f03100cc700c00000000c0000c7c331
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3f300fcc0cc300f0cc3ffcf20c33b3cf2033c83cf23f3cb30ce
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 2) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 4632695207
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77497493573625a497640005a422810001495a47407700b4935000eba4ace1cd48000281000000004000004ad2100000e5a4ace00000002281
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9b495a32cee68000483000e0009c5c003da4271701dd2b49a28ee68005a2600000114e08000484538201dc0001a28ee6d24ba46
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982310458841) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1495a4ba00b495a4ba48b49524b000b69080010000), (unpackWindows 4 3 5 0x1dc77340038000), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982310458841) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 4632735207
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf433dccf4f3d00c70310000cc0f303c31
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff338c33303fcf203cb0f233c8cce
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 4632775207
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8033100cf4c33dcf3000031000000cc00f300f031
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f0c33b30ce303c80cf2333cb3033
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 4635847207
noncomputable def c514tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e602c6344079d2348b93de6001634407996348b9000000004018b4800028100000008a04079c6348b9
noncomputable def c514tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11a39c78000468e38201d80001628000004538201e718c6344079d2318d101e71a4634400051ce382
noncomputable def c514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32638179537) c514tll c514tlr
noncomputable def c514trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf48c69380039631a4e000f18c6938003968ebb2000148d1c78ec58005a2601d802d1cb807b80b1a4e
noncomputable def c514trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf48d26ec00396349bb000f18d26ec003c68e9bb000e58d1d78ec58000483000e000985c07b80b49bb
noncomputable def c514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013520974) c514trl c514trr
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615134) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x52348c6858d005a4691a46318c4b1880b18d1c00140010000), (unpackWindows 5 3 5 0xf701d8762c0038000), c514t⟩
theorem c514tll_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tll.values = true := by
  decide +kernel
theorem c514tlr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tlr.values = true := by
  decide +kernel
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32638179537) c514tll c514tlr (by decide +kernel) c514tll_closed c514tlr_closed
theorem c514trl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514trl.values = true := by
  decide +kernel
theorem c514trr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514trr.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013520974) c514trl c514trr (by decide +kernel) c514trl_closed c514trr_closed
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615134) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 4639047207
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233cbc310000031c0c7032
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0ff338c33303c30f
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 4661447227
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff30031c3303cc000000c03333cc
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfe30ccc0f33cbcf2c0c80f2c3c8cfe
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 4661447287
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003130f33c3cc000c403cc0000000c0c030303cc
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f2003cb00f2303cbc33100cc7033130cc4c032
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe3f3cbfcf2000f83cf2c33c8ccf2f33cb3cf2
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cf3cc3ff30f0033c330fcc0cc300fcc03f330f
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 4661447467
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c7031f0c4ffc00003fccff3ffc
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303ccfec3c8cf2f3cbcfe
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 4664695207
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77497593573625ac97640005a422810001595a47407700b5935000ebacace1cd48000281000000004000004ad2100000e5acace00000002281
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9b595a32cee68000483000e0009c5c003da4271701dd2b49a28ee68005aa600000114e08000484538201dc0001a28ee6d64bac6
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982310589913) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1595a4ba80b595a4bac8b59564b000b69080010000), (unpackWindows 4 3 5 0x1dc77340038000), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982310589913) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 4664775207
noncomputable def c520tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c43cf103cc4f03100cc430f1cff000fc00ff003cc0000000cc0cf3000031
noncomputable def c520tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f230ff4cf3d00ff4c03230cf73ff100cf40ff10cfc733f10ffc40f3d
noncomputable def c520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c520tll c520tlr
noncomputable def c520trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff80ffe333f830fecc3f803fe33cf8c03e30cf80ff2333c8c3f233fc8c0fe
noncomputable def c520trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfcff3c33cfcc33f3ccfccf3f330f0fc3f300fcc0cc300f0cc3f3f0f
noncomputable def c520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c520trl c520trr
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c520t⟩
theorem c520tll_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tll.values = true := by
  decide +kernel
theorem c520tlr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tlr.values = true := by
  decide +kernel
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c520tll c520tlr (by decide +kernel) c520tll_closed c520tlr_closed
theorem c520trl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trl.values = true := by
  decide +kernel
theorem c520trr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trr.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c520trl c520trr (by decide +kernel) c520trl_closed c520trr_closed
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 4667847207
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcb03ecfcbcf20fc8ff2c3cb03203cb0310000031f0c4cf2
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf303fc0ff33cffefff83fe33fbcfecff8c33
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 4866247227
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c33c0c8031c0c40cc000000cc3300f2
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 4866255247
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c33c0cb03100370cc00000cc00c40f2
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 4866279247
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c800f2c03cb000d30cc7c331300c80331000c700313033000000030300c0f03330331
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc3f330f3cc3f300fcc0cc300f0cc3ffcf2cf3c8fcf2f33c80cf2c33c8ccf20f3c80033
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 4866303247
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c33c0cb03100370cc00000cc00c40f2
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 4866319247
noncomputable def c526tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cc000c400cc30330cccccc3003cc00000000c00c3033cc0
noncomputable def c526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c30dc03370ccdc3034030d00037000d03037030d
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c526tll c526tlr
noncomputable def c526trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc330f0ccc033cc0cc0c33033c8ccf230cc800f2303c80033
noncomputable def c526trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c3c0fcf03c330fcf3cc300f30ccf3333cc3cf300f
noncomputable def c526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c526trl c526trr
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c526t⟩
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tll.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlr.values = true := by
  decide +kernel
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526trl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trl.values = true := by
  decide +kernel
theorem c526trr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trr.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c526trl c526trr (by decide +kernel) c526trl_closed c526trr_closed
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 4879047267
noncomputable def c527tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331ccc40310f333ccc0c73c003330c000000c00f030cc
noncomputable def c527tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec0383f233cbcf2cfcb33203cb032fcc40320ccb0f2
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c527tll c527tlr
noncomputable def c527trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc33300ccc333ccfcce0f3b0cecc380ce333b3ce
noncomputable def c527trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf3c3ff0f333fc0f0c3f00f3fcc00f303f30f
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tll.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tlr.values = true := by
  decide +kernel
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527trl.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527trr.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 4885447267
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c31300c8303130f300031030c4c30030330cc0000000c00000c00cccc
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f3333cc0cf3c33cc3cf030e0033b000e30cc800f2c303b00ce
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 4888647267
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f0038cf2f3c8c3303cb031c0cb0cc00000cc00c70f2
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 4866255327
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0d300c8003130f30cfcc030c43f0030330330000000030003c00cccc
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f33f3cc3cf3cf3cffcf3c33ccccc00f230cc8cf32cc0cf3f33
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 4866263327
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0d00cc7033103034c0cc000003300ccc000031
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3cccf2003c8c0f2033cb3033
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 4866271327
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f30cccc00f303f0000000330003c00c0cc
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc8cc3200cc80c0d33f300031030c4c032
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c532tll c532tlr
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03f3ff30c03f33f3cf3cc33f30ffcf30f3cfccc30f3cf0cccf32003cb3033ccccc3cf3
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 4866295327
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8c332000c40c0d300c8cccc30f303f0000000330030330cfcc
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f33003cb3033cf0cf30f3
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 4866303327
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8c332000c40c0d300c8cccc30f303f0000000330030330cfcc
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f33003cb3033cf0cf30f3
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 4866311327
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc32000c8c032030c4cfcc000c40c0d3333000cc3033033000000003000fc00c3cc
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3c0fccfcf30f3cf3cf3ff3ccccc3c33cf0cc303333cc800f2cc0cf3f33
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 4866319327
noncomputable def c536tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20bc268da4c01e16ebe8b00038134d40000fd7d35000006adda1c000000004000006ac910000016ed04000780009a2c
noncomputable def c536tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4538200009a6ac740003e9ab1d01e0da6acb4000592228182f0fa36930f05d1b4d6000000008a040007682281
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2249546324556) c536tll c536tlr
noncomputable def c536trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x535648382f0da6a76a0bc3e9a9da3c16000120c0785bb458a00014114e08078000058a01e1ab2562a0bc269a9da
noncomputable def c536trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5e27d7d1bad78981346eb5e2746d1bac003d356ec3000f648a05c003f6828173c174d5b09cf05eadd7d3
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534359) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38032258) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1ab75f4d369a4d354d5adda75f4a36804d2dd7be8d6d1a9a375648009ed0564880010000), (unpackWindows 5 3 5 0x417801e0782c0038000), c536t⟩
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tll.values = true := by
  decide +kernel
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tlr.values = true := by
  decide +kernel
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2249546324556) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536trl.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536trr.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534359) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38032258) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 4866335327
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc0cc0031000003300303300c3d
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 4866351327
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f30c0cc333303f00000000c000cc000f0c
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc8cc3230cc80c3d33f303fcc000c4c032
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c538tll c538tlr
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03cfff30c03cf3f33f3cf33f3cffccf0f3cfccf30f3cf0cc3f32003cb3033ccccf3cf3
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 4866359327
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c8cc32030c4cfcc000c40c3d33330c0cc0333033000000003000fc00c3cc
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3c0fccfcf30f3cf3cf3ff30fccc3333ccccf303333cc800f2cf0cf3f33
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 4866375327
noncomputable def c540tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf5b56ce0ee5a5b2b40000e04cace1cb835ad92c82e0d6b64b0003cad5b3872e096b64b1cb8012d92c82e004b64b000056d5100000000004000004ad510001dc00264b20b825ad92c
noncomputable def c540tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x82e0d95aab40775ab6aad01dcd95aab40002656a9d00016adaa75cb83656aad00000008a04ee5d6d5b405c175b56d00ee5cad5b403b96d6cad01705b5b2b405c172b56d000005aa2281
noncomputable def c540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582063889216) c540tll c540tlr
noncomputable def c540trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x72e12b5576a0b84ad55da72e0d6c9769cb825b25da82e096c976a0b835b25da72e004c97680774ad558a01dd5b55628000544538282e16adaab4000004538201dc000162a0b801325da
noncomputable def c540trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b976ada15d705dab68573b96d95a15cee5a6568575c16995a15d705b6568575c1696b5b2d70580096cb5c1604b5b2c003800271782e15b55768ee58000483000f6a89c5d705b5ad6cb
noncomputable def c540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973628523994) c540trl c540trr
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973632592557) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x16ad9b2b2656adab2b55ad925b20264d6b52d6812d00136a880010000), (unpackWindows 7 3 5 0x105c1cb800ee5c16772c0038000), c540t⟩
theorem c540tll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tll.values = true := by
  decide +kernel
theorem c540tlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlr.values = true := by
  decide +kernel
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582063889216) c540tll c540tlr (by decide +kernel) c540tll_closed c540tlr_closed
theorem c540trl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trl.values = true := by
  decide +kernel
theorem c540trr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trr.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973628523994) c540trl c540trr (by decide +kernel) c540trl_closed c540trr_closed
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973632592557) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 4866391327
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8c332000c40c3d300c8cccc30f303f0000000330030330cfcc
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3cf3ccfcf3ff3ccccf3f33003cb3033cf0cf30f3
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 4869447347
noncomputable def c542tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f3030ccc300cc0f0000c0000300030300c
noncomputable def c542tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8f31fcc7032f0c433100c703130c7331
noncomputable def c542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c542tll c542tlr
noncomputable def c542trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3380cec338ccecfcb00ec3c8cf2f3cb30e
noncomputable def c542trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cf0ffc3cccf3fccc0f30ccf3333cfc0f
noncomputable def c542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c542trl c542trr
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tll_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tll.values = true := by
  decide +kernel
theorem c542tlr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tlr.values = true := by
  decide +kernel
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c542tll c542tlr (by decide +kernel) c542tll_closed c542tlr_closed
theorem c542trl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542trl.values = true := by
  decide +kernel
theorem c542trr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542trr.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c542trl c542trr (by decide +kernel) c542trl_closed c542trr_closed
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 4875847347
noncomputable def c543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73310f333cc00000ccc330031
noncomputable def c543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c8cf2f3cb33200cb0320cc80f2
noncomputable def c543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c543tll c543tlr
noncomputable def c543trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf38ccef3383cecc380ce003b00e0c3b0ce
noncomputable def c543trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3c3ff0f333cc0f3ccccf33fcfc0f
noncomputable def c543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c543trl c543trr
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543tll_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tll.values = true := by
  decide +kernel
theorem c543tlr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tlr.values = true := by
  decide +kernel
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c543tll c543tlr (by decide +kernel) c543tll_closed c543tlr_closed
theorem c543trl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543trl.values = true := by
  decide +kernel
theorem c543trr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543trr.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c543trl c543trr (by decide +kernel) c543trl_closed c543trr_closed
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 4879047347
noncomputable def c544tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331ccc40310f333ccc0c73c003330c000000c00f030cc
noncomputable def c544tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec0383f233cbcf2cfcb33203cb032fcc40320ccb0f2
noncomputable def c544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c544tll c544tlr
noncomputable def c544trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc33300ccc333ccfcce0f3b0cecc380ce333b3ce
noncomputable def c544trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf3c3ff0f333fc0f0c3f00f3fcc00f303f30f
noncomputable def c544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c544trl c544trr
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tll_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tll.values = true := by
  decide +kernel
theorem c544tlr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tlr.values = true := by
  decide +kernel
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c544tll c544tlr (by decide +kernel) c544tll_closed c544tlr_closed
theorem c544trl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544trl.values = true := by
  decide +kernel
theorem c544trr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544trr.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c544trl c544trr (by decide +kernel) c544trl_closed c544trr_closed
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 4885447347
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3230cc83f31030c43331300c8c3cc33f30c0cc000000300333300031
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0fcf3cf33f3cffcf3333cfccf3033003c80ccecf0cf30f3
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 4888647347
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2cccc4c032003c8033100000c0cc000c43331
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3f3033333c80cce33338300f
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 4895047347
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f20ccc73331300c8cccc000c4c0cc000000cc0033300331
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f33330c03f300fcc0cc0333333c80cce333383333
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 4907847347
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf23c3cbf331300cbc032000c4333100000c0ccf0330f331
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03ffcfecc0cc300f033f83cfe0ccf8f33efccf8fcfe
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
