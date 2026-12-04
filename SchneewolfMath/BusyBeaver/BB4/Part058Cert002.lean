import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c312M : Machine 4 := unpackMachine4 181029287
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d200001226904800291d6ae8293ed00000000228100012788a040558052a3c5b56014a8f005580001000000000040209380001000000293c400aba0a4fb40
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaba000284b6ae8000a12d74800527a62ada293d769ab68a4f5da000a00016280028a4f58a015727d9b456d5c9f66d1a4120000e080000052796
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099181) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa4293c0010000), (unpackWindows 10 3 5 0x1aba15745d20d5b4ab6adab015748240028000), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099181) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 309029287
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a640009d0e4e500003034c9c000142d463000030300000141a58c630000303728c0000c0c002800048a00010688a040028002825015201424d00000000100015200004000000a0d10000000008a040028a0d48a
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa028340010000), (unpackWindows 9 3 5 0x15324c9d2728054b946518c63180028000), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 437029287
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ef000c300d0c0c830f23c030003100000f000003000331
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 885029287
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330d0f0373c0d0c034003100cc7300d3c03000c03c300fc0000000f0003cc00fc0c
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30cfc333f30fbc03e030fbc033cc3cb33320c3c83c320c0cb3032cf0c8003e
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 949029287
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a640009f0e4f580003834c9e000162d673800038300000141a58e7380003837ace0000e0c002800048a00010688a040028002825015201424d00000000100015200004000000a0d10000000008a040028a0d48a
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa028340010000), (unpackWindows 9 3 5 0x15324c9f27ac054bd6759ce739c0028000), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 1077029287
noncomputable def c317tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30000c03c300f30000000f0003f000ff00
noncomputable def c317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc034003100cc4f30c3ff00f00c3f030ff0c
noncomputable def c317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62400) c317tll c317tlr
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fcfccf3f0fcfcf33f30cfc333f03cc0c3e0f3c8003e0f0c8330d0fc3430320c3cbc033
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c317t⟩
theorem c317tll_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tll.values = true := by
  decide +kernel
theorem c317tlr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tlr.values = true := by
  decide +kernel
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62400) c317tll c317tlr (by decide +kernel) c317tll_closed c317tlr_closed
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 1205029287
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfbc0333c3c830320c3cbf0f200cc7f00c000c400c000000f0003c030300d
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 2613029387
noncomputable def c319tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc300f3000030030c00f000fc000000030003c0003300
noncomputable def c319tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d00cc4000d0c034c0313c030fc0c000c4cc31
noncomputable def c319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61632) c319tll c319tlr
noncomputable def c319trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c800320c0cb303230c34330d0f0373c0d00c37330d
noncomputable def c319trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300f030f8cc3e0c03c003ecf0cb33320c3c8c03e
noncomputable def c319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c319trl c319trr
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c319t⟩
theorem c319tll_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tll.values = true := by
  decide +kernel
theorem c319tlr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tlr.values = true := by
  decide +kernel
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61632) c319tll c319tlr (by decide +kernel) c319tll_closed c319tlr_closed
theorem c319trl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319trl.values = true := by
  decide +kernel
theorem c319trr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319trr.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c319trl c319trr (by decide +kernel) c319trl_closed c319trr_closed
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 3893029387
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf8300f0c0c8300d300c830f200cc4f00c000c4f00000003300000300c00d
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 9013029387
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c0f30c8c0d00c8cf20cc7c0c00c7c000000c00030000d
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 10293029387
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e303cc0d30c8cf2f0300310003c000300331
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 14133029387
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fcc0d30c8cf2f0300310003c000300331
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 15413029387
noncomputable def c324tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf9a9b62c00222a6d8b000f8a9b62c00226a6d8b2eb9800030800000000400054800010000002a3c402eb98000318
noncomputable def c324tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b80545e1003e2a6d6c400f9a9b5b12dd6001a93400051e2281015203530f00029a8fe5c00000008a040028002a25
noncomputable def c324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683143228) c324tll c324tlr
noncomputable def c324trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11580d4dbe00000151e5805b80d47ae045601536f80028a8f48a00222a3d7c40089a8f5f1000a00012280029a8f48a
noncomputable def c324trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14db3ffc0029a98ba700014db3f1c00051fc8972dd6001a7481f58054dee07d603537b80028a98ba7
noncomputable def c324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787455420882) c324trl c324trr
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562714081) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1a9b1536035002a1a8f151e00180010000), (unpackWindows 6 3 5 0xf80b700225bac0028000), c324t⟩
theorem c324tll_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tll.values = true := by
  decide +kernel
theorem c324tlr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tlr.values = true := by
  decide +kernel
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683143228) c324tll c324tlr (by decide +kernel) c324tll_closed c324tlr_closed
theorem c324trl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trl.values = true := by
  decide +kernel
theorem c324trr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trr.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787455420882) c324trl c324trr (by decide +kernel) c324trl_closed c324trr_closed
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562714081) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 21813029387
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4331f303c0cfc33f000303c000000c003c00cc0
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fc3323cc8cf20334032303430d3c34c32
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 23093029387
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33fc0f033f0c0303cc00003c00fc003c0
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcff200f80fe30c8f320cc4c0d3c34cf2
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 309029487
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a660009d0e6e500003034cdc000142d463000030300000141a58c630000303728c0000c0c002800048a00010688a040028002825015201426d00000000100015200004000000a0d10000000008a040028a0d48a
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa028340010000), (unpackWindows 9 3 5 0x15334cdd3728054b946518c63180028000), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 437029487
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3efc00c300d0c0c830f23c0f0003100000f000003000331
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 949029487
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3efc0cc300d0c0c830f23c0f0003100000f000003000331
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 2613029587
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8ccf3034c3233c80310cc40c00003c00f0f300d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 3893029587
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4331f303c3cfcf3f000303c000000c003c00cc0
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e333ccf200fb03e00c8c32303430d3c34f32
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 9013029587
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc0f0f3f3c3c03f000000c00f0000c0
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cf3233c803e3c340320034c0d0c34c32
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 10293029587
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7c3cfcf00c00003c00fc03cc0
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c03e0cf8f323034f0d30c8cf2
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 14133029587
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e33fcc0d30c8cf2f0f00310003c000300331
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 21813029587
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x31f3f3ffcf0f0fc0ff03f3c3303f000303c000000c003c03cc0
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3fc8f3233c803e30c83cd00c830d0034c0d3c34332
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 23093029587
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7cfcfff03c00003c000303c3c
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3fe33fcff23034c3233c803e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 123429287
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300dcc0340031300c7c0310c030f00c0000300003c003f00c
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc003f000c003e300fbc03ecc3c8f0f2cc0c800f20c3cbf0f2
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 187429287
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c800f2c00c4300dcc034f00cfc030300c00000f000cc0300031
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000fc003c00f8c03ef00f8f0f2fc3c830f2303cbc0f2cc3c8003e
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 251429287
noncomputable def c339tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf8d80488503e3624221431258908440c4968421100f8d8002850000e01530f31258002440000000004000558000100c49600004031258048440
noncomputable def c339tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e2484228b4f890002a2d3e2401228b4f890908a2d000f0853170000000228101da0142140076891085001da84421400028002a2d
noncomputable def c339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1068810405968) c339tll c339tlr
noncomputable def c339trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10852e78002800058a3e240001628000005479601f084429b40000a8f382000e88428d407c0050a6d01f024429b40004297382
noncomputable def c339trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f0884254c003a2146e201f0000a54c07c0a1095301f0245372807c2114dca3e242441708f8921105c201f001537280038a146e2
noncomputable def c339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1067568137666) c339trl c339trr
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 950078005) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x842801511080a10422024400282108121001200010000), (unpackWindows 5 3 5 0xf83e24001c0028000), c339t⟩
theorem c339tll_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tll.values = true := by
  decide +kernel
theorem c339tlr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tlr.values = true := by
  decide +kernel
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1068810405968) c339tll c339tlr (by decide +kernel) c339tll_closed c339tlr_closed
theorem c339trl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339trl.values = true := by
  decide +kernel
theorem c339trr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339trr.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1067568137666) c339trl c339trr (by decide +kernel) c339trl_closed c339trr_closed
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 950078005) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 315429287
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2c03cb300dc00c4300d0c0c8f00cfc030300c00000f000cc0300031
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc003f000c0003300fbc03ec000ff0f2000fb30f2f03c830f23c3cb003e
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 443429287
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb00300c8c3203c80310037c000000c003030c0d
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 571429287
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330c80f200f80310003c003030c0d
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 763429287
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e300cc300d0c0c800f20c03000310000330003c000c00d
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 891429287
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8300dcc03430323c033f00c00000f0000c0300031
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c033300fbc03e300cff0f20c3cb30f23c3c8003e
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 955429287
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf20c3c8300dcc03430323c033f00c00000f0000c0300031
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cfc033cc0ccf033300fbc03e3c3cbf0f2000f8c033
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 1083429287
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c300313f03fc03033f003303c000000c003c03cc0
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f300fb033ccccc323cc8f0d303430d00c80f2
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 1211429287
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c033000f8c0333c3c800f20c3cbf0f20c037f00c000c4300c00000f0003c0303032
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 7739429387
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c80f200f80310003c003030c0d
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 187429487
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc037c0310c037f03c00000f0000c0f00031
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00fc03e3c00ff0f2cc0c800f23c3c8003e
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcfcc3f00), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 2) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 315429487
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032003cb00310c037300dcc0f3f03c00000f0000c0f00031
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf003fc00c0003c000fc003000fb003ef03c8f0f2fc3cbc03e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fcc00), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 443429487
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c80f200f80310003c0030f0c0d
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 507429487
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c80f200f80310003c0030f0c0d
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 955429487
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc00f2000f8f033000c4300d00000f0000c0f03032
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 1147429487
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34f3c00c4c0df303fc00003c00fc00c3c
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf303c803e3f34c323cc833e
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 7739429587
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03c803e30c8c0d3c34f323cf3cc030f03000003c00fc00031
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 126629227
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3200f80310003c000030c0d
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 126629247
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3200f80310003c000030c0d
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 126629267
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030cc0d00c8c3200300310000c00f00000d
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 126629287
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c803e000c0310003c000030c0d
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 126629327
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3200f80310003c000030c0d
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 126629347
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3200f80310003c000030c0d
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 126629367
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030cc0d00c8c3200300310000c00f00000d
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 126629387
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c803e000c0310003c000030c0d
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 126629427
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030cc0d00c8c3200f00310000c00f00000d
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 126629467
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3200f80310003c0000f0c0d
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 126629527
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f0cfcf3f03c00003c00030003c
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333c8ff200f8c0dfff00310cc4c32
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 126629567
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3133f03fc3ff0c3c0003c0000f00fc
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c03e30c80f20fc80fe
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 126629587
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3200f80310003c0000f0c0d
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 190629207
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c03230c803e00c400d0000c00f000c0d
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 254629207
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330c803e00c4000f000c0d
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 1598629207
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e030cc0d0003c0000c4c32
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 7998629207
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e030cc0d0003c0000c4c32
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 9278629207
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e030cc0d0003c0000c4c32
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 14398629207
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc03230c803e00c400d0000c00f000c0d
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 446629207
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80c33c34c323ccbcc000c43000003c00fc00c0d
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 510629247
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0d0c037300d00cc7c031f30c7c3313f030f0c03c030fc0000000f0003cc000031
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0c3f30f800c3f00fb30f2000f80c3ecccc83c32cf0c830320cc37330dcc0c830f2
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211981) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211981) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 510629327
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80c33034c3233cbc0c00c400c0003c003030331
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 510629347
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3233c803e00c43310003c00f030c0d
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 510629527
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c0003c000f00cfc
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cff200f8c3200c43313034cf2
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 510629547
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7f3c00c7cc00003c00fc03c3c
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03e0cf8f323c34ccd30c8cf2
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 574629207
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd3303cc000c4f000000c00f003f00
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3200f8c320c34f0d00c8332
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 638629207
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303030c03e30c8f32000c0313037f000003c00f300f0d
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 766629247
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc034c031f00c4300d3c033f00c00000f0000c0300031
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f30c3cf30f33c3cfc03ecc0c8003e300f800f3
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 766629267
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e003cc300d300c830320c03000310000330003c000c00d
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 766629287
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033003cc300d0c0c8003e0c03000310000330003c000c00d
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 766629327
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33034c3200f8c0c0003c000030031
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 766629347
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03ccc0d00c8c3230300310000c00f00000d
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 766629367
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3200f80310003c003030c0d
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 766629427
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3200f80310003c0030f0c0d
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 766629527
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0c3c0003c000f03c3c
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333c8ff200f8c0dfff00310cc4c32
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 766629547
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3323cc803e0334032303430d3c34c32
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 766629567
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0fe30c803e0ff8ffc00c4c3c0003c0033f0c0d
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 830629207
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf330c803e00c4000f000c0d
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 8574629207
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f300f8c323cc8c3e3037cc000c43000003c00fc00f0d
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 9918629207
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c03230c803e00c400d0000c00f000c0d
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 15038629207
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e03ccc0d0003c0000c4c32
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 23998629207
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f30ff80f330fcc3200f80310003c0030340fe
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1086629227
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1d74ce6140536000271e5c00015c5d368d0015a09c5e04c00568a7178130014d09c5e02400534a71780900000717242000000000000800014d000002008113400002822044d00000a28
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x2140400005c9085010001d339861c00007398618700001d861861c1a81e0000987036078000a61c000057174ce6814d80029c797056a000a71e5c36078000261c1a81e00029870
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95245197319772) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x133941c0800003987070215a80009845e4536000a6117915a80029845e4d81100029c356a044000a70d4000061861c1d0000133987074000039861c1d00014000270d4536000261179
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x534a7174e0c015a29c5d38336044000a3589a81100028d62000002717240c56a000a7174636044000235880000002717160001400003428000571724d0a14d80029c5d19a81100008d62
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1636239106) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1563661333) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x29c00271861839861339829c5c27177174d74ce00029c5c9000080000), (unpackWindows 8 3 6 0x15a80536000569a81136044014d000140000), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95245197319772) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1636239106) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1563661333) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 1086629267
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc830320cfc80f313ff3000310c0340fcc0cf30f3cc03f0000003c00003c03c3303fcc
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffcc0ff30ffcc33f3003ccf0f33cfcccffef0ff80ffe00ffbc03e303fbc0fe30ffbcffe
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 1086629327
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0cf3003c00003c00fc03fc0
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03ccf3233c8ff23034f0dff300310cc4c32
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 1086629347
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33cccf3003c00003c00fc03fc0
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333c8ff200f8c320cc4c0d3c34f32
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1086629527
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c0003c000f00cfc
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccff200f8c3200c43313034cf2
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 1086629547
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7c3cfcf3cfcf3003c00003c00fc03fc0
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e03cccf23fc803e3f34c323034f0d3334f32
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 8830629207
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7fc000c7f000003c000c03cc0
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe03cc03e3c34c323cc8cfe
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1214629227
noncomputable def c405tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8fb82c57d339ee0b15f4ce7a22c57d30fe88b15f4c8fa22c57d30fee0b15f4c000fb9efc90003ab15f24000f59efc93cf68000508000000004000568000100000e2c57c93cf68000528
noncomputable def c405tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfe8ee7bf4c8fa3b9efd323ee567bf4ce7a359efd30fee567bf4ce7b959efd339ee2b15f4c3fa359efd30fee2b15f4c8fa2ac57d339e8ab15f4c8fb8ac57d323e8d67bf4c
noncomputable def c405tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1093248573260) c405tlll c405tllr
noncomputable def c405tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x39ee0002b603fb8002ad80fee0002b60f47c0563953dcf0158e548fb8000ad83d1f0058e54f73c01639539ee6e7bf4c3fb9b9efd323ee6e7bf4c01fc016395007f0158e54
noncomputable def c405tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x39e7800ac3501fc0159fc4fe7800ac3500000008a040028002c358f9e002b0d407f4f73e6cf47d3dcf9b3d1f62b3e6ce7b8002ad8007f62b3e6cf73d8acf9b3dcf4f73e6c
noncomputable def c405tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2469069368160) c405tlrl c405tlrr
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3979537268556) c405tll c405tlr
noncomputable def c405trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d1f0158abef73c0562af80004f73d9e00000162a5800062b3d9e01fc0562af800062a938200013da4e0bd1f01567f1f73c0159fc407f01567f1f73c0559fc4002800068a
noncomputable def c405trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7f62b38f2f47d8ace3ca3e7800a6dae79e0009b68fe7800a6dae79e0029b6bdcf4f73dc63f9e0009b6807f4f73dc6f47d8acf71bdcf62b3dc6f47d3dcf71a3e780026da
noncomputable def c405trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34194800070) c405trll c405trlr
noncomputable def c405trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23ee2b159fbe7b8ac567ef9e8ab159fb3fa2ac567ee3e8ab159fb3fb8ac567ec000567b4830001b9ed20fdcf4f738f201fd3dce3cbd1f4f738f200002c5520c003ab159fb
noncomputable def c405trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23ee6e7b9fbe7b9b9ee7ef9e8ee7b9fb3fa3b9ee7ee3e8ee7b9fb3fb9b9ee7ee3ee567b9fbe7b959ee7ef9e8d67b9fb3fa359ee7ee3e8d67b9fb3fb959ee7ec003ee7b9fb
noncomputable def c405trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030207995) c405trrl c405trrr
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4247557716210) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4200209934321) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1b9eeb3d815800b0ac5458acf73c56600280010000), (unpackWindows 15 3 5 0x1ee7bd1f00fee7b91f70fee73d18fa27f479e7c7cf3f9e001c0028000), c405t⟩
theorem c405tlll_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlll.values = true := by
  decide +kernel
theorem c405tllr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tllr.values = true := by
  decide +kernel
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1093248573260) c405tlll c405tllr (by decide +kernel) c405tlll_closed c405tllr_closed
theorem c405tlrl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlrl.values = true := by
  decide +kernel
theorem c405tlrr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlrr.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2469069368160) c405tlrl c405tlrr (by decide +kernel) c405tlrl_closed c405tlrr_closed
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3979537268556) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trll_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trll.values = true := by
  decide +kernel
theorem c405trlr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trlr.values = true := by
  decide +kernel
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34194800070) c405trll c405trlr (by decide +kernel) c405trll_closed c405trlr_closed
theorem c405trrl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trrl.values = true := by
  decide +kernel
theorem c405trrr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trrr.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030207995) c405trrl c405trrr (by decide +kernel) c405trrl_closed c405trrr_closed
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4247557716210) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4200209934321) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 1214629247
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc320fc803e00c700d0003c003330c0d
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1214629267
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c0d30c8fcc0003c003330031
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcf3fec0fb0fe0ff80f3
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 1214629327
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf80f33cc8f0d30c83f200c430c3333f000003c00f300c0d
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 1214629347
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf300ccc00c4f000000c00f003f00
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3f200f8c320c34f0d00c8f32
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 1214629367
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80f30fc8c323cc803e3034ccc00c7f000003c00f300f0d
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 1214629527
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccff200f8cf20cc4c0d30c83f2
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1214629547
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff00313f03fc033f3f003303c000000c003c03cc0
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc3323cc83f20f34032303430d3c34c32
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1214629567
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30fc803e0ff80313034cfc0003c003ff0c32
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 1278629207
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03e03ccc0d0003c0000c4c32
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 1281837207
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c800f00c4000f000c0d
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 2561837207
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c800f00c4000f000c0d
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 4225837207
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c800300c400d0000c00f000c0d
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 4353837207
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c800300c400d0000c00f000c0d
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 4865837247
noncomputable def c419tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c0cc300c0c00030300c0f0300fc000cc00f0000000030000f000f300
noncomputable def c419tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc330f0cc30333c0cc0c333fc0c00333f00cfc300f00c3f03300cc
noncomputable def c419tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61632) c419tlll c419tllr
noncomputable def c419tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc7f331f0cc43331cccc40331c0cc7c031000c70031f30c4c331
noncomputable def c419tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf034030d33037cc0d0f037300d03037c00dc0034c00d0c0370c0d
noncomputable def c419tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c419tlrl c419tlrr
noncomputable def c419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c419tll c419tlr
noncomputable def c419trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cb0c32c00c83032cc0c8f30dfcc34330d30c37c30dccc340032
noncomputable def c419trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0033cc3c8f0f2fc3cbc332ccccb0332cf0c8033230cc830f2
noncomputable def c419trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c419trll c419trlr
noncomputable def c419trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0ccfc33330cfcc330f0cff033030cf3033f00cc30333c0cf0c33
noncomputable def c419trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f03ffc0ff303c3c0fcf03c0c0fc303cc00f0003f000ff003ccc0f
noncomputable def c419trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c419trrl c419trrr
noncomputable def c419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c419trl c419trr
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c419t⟩
theorem c419tlll_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tlll.values = true := by
  decide +kernel
theorem c419tllr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tllr.values = true := by
  decide +kernel
theorem c419tll_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61632) c419tlll c419tllr (by decide +kernel) c419tlll_closed c419tllr_closed
theorem c419tlrl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tlrl.values = true := by
  decide +kernel
theorem c419tlrr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tlrr.values = true := by
  decide +kernel
theorem c419tlr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c419tlrl c419tlrr (by decide +kernel) c419tlrl_closed c419tlrr_closed
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c419tll c419tlr (by decide +kernel) c419tll_closed c419tlr_closed
theorem c419trll_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trll.values = true := by
  decide +kernel
theorem c419trlr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trlr.values = true := by
  decide +kernel
theorem c419trl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c419trll c419trlr (by decide +kernel) c419trll_closed c419trlr_closed
theorem c419trrl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trrl.values = true := by
  decide +kernel
theorem c419trrr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trrr.values = true := by
  decide +kernel
theorem c419trr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c419trrl c419trrr (by decide +kernel) c419trrl_closed c419trrr_closed
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c419trl c419trr (by decide +kernel) c419trl_closed c419trr_closed
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 4865837287
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c00f30000c00fc00ff000c300fc000cc00f0000000030000f000f300
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x34300d3fc30003100cc4f00c3f0303fc00cf00f3c03ff00f30c
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc830f2030c83c3200cc83f0d000c8330d0f034030d03c343032
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c0ff33cfc3f3f3fcfc333f3ccc0c33000cfc033f30cfc0f3
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 4865837447
noncomputable def c421tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f000c03c0f0f000000003000cc003f000
noncomputable def c421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0034000d30037f0313c3f3f0fc000c40331
noncomputable def c421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c421tll c421tlr
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03c300f3c03ff0330c0ccf0330003c30f20c0cbf032300c8f00dfc0340032f00c80033
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c421t⟩
theorem c421tll_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tll.values = true := by
  decide +kernel
theorem c421tlr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tlr.values = true := by
  decide +kernel
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c421tll c421tlr (by decide +kernel) c421tll_closed c421tlr_closed
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 4865837487
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc4000d3c3f3f0fc000c400c03c0f330000000030003c00030fc
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00ffc03cf033fc0cc000f0c0c830f20c0340032f00c80033
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 4865837547
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd00c43313cf0c3cf0f3f3c3303f000303c000000c003c03cc0
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f00cc0f233c83330cc803230c80cd0c34f0d3334f32
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 4936237207
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c031f00c400310000030003c0030031
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0037f0f10003730f1303c7c0f10c3c4f0f1
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c038300ecc0383032cc0340032c00cb3032
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003f000f3003fc033000cf0033300cc000f
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 4942637207
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd0c3c4f0f1fc3c400310000030003c00000f1
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf000ccc033f00ccf00e000c830320c03bf00e
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 4952237207
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3230380f10037c000000c0000c4c0d
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 4955437207
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e00c8c3230380f10037c000000c0000c4c0d
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 4958637207
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3230380f10037c000000c0000c4c0d
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 4965037207
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3230f80f10037c000000c0000c4c0d
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 4984237207
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd3037cc000c40f13c03f000000c00f000cc0
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333003cc3e3cf803330c83323c340cd00c8f32
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 4990637207
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3200f800d303403200c40f10000c00f0003f1
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3003c0cf3ff803303f8cfe0ff80f3
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 4993837247
noncomputable def c432tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4f00cfc030300c0000030003c003300c
noncomputable def c432tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cb300d000cb000d300c7c03100034300d
noncomputable def c432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c432tll c432tlr
noncomputable def c432trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c830f2cc3c8c0f2cc0c800f2c03cbc0f2
noncomputable def c432trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003f000f3003fc033000cf0033300cc000f
noncomputable def c432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c432trl c432trr
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c432t⟩
theorem c432tll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tll.values = true := by
  decide +kernel
theorem c432tlr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlr.values = true := by
  decide +kernel
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c432tll c432tlr (by decide +kernel) c432tll_closed c432tlr_closed
theorem c432trl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trl.values = true := by
  decide +kernel
theorem c432trr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trr.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c432trl c432trr (by decide +kernel) c432trl_closed c432trr_closed
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
