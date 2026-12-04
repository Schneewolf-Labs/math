import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c2368M : Machine 4 := unpackMachine4 8937445377
noncomputable def c2368tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f313f0c433313ccc43f0c000c0330c03c30f031
noncomputable def c2368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbff323c3cbfc32003c7f032030cbf332
noncomputable def c2368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2368tll c2368tlr
noncomputable def c2368trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f8303e030f8fff2ff3c8f3f2fcfcbfff2
noncomputable def c2368trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cfccf00fcc0ff33c33c33cf
noncomputable def c2368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c2368trl c2368trr
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2368t⟩
theorem c2368tll_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368tll.values = true := by
  decide +kernel
theorem c2368tlr_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368tlr.values = true := by
  decide +kernel
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2368tll c2368tlr (by decide +kernel) c2368tll_closed c2368tlr_closed
theorem c2368trl_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368trl.values = true := by
  decide +kernel
theorem c2368trr_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368trr.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c2368trl c2368trr (by decide +kernel) c2368trl_closed c2368trr_closed
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 7721445397
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc32fccc8ff31003c7f0323c0c4fc31000c0330c0fc30f331
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c0c0f3c33cfccffffc8303efc3cbfcf2fcfc83c3e
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 7721477437
noncomputable def c2370tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3f3c0f3f03ffc03f30000c00c300ccc0f0f0
noncomputable def c2370tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0320333433cd0ff34ff313c0c4fc313ccc400f1
noncomputable def c2370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c2370tll c2370tlr
noncomputable def c2370trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ffffc8303e0f0fbfcf2fcccbff32fc3cbf3f2
noncomputable def c2370trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf33f3cfccf3033cf0cf3333cc3cf
noncomputable def c2370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3855) c2370trl c2370trr
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2370t⟩
theorem c2370tll_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370tll.values = true := by
  decide +kernel
theorem c2370tlr_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370tlr.values = true := by
  decide +kernel
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c2370tll c2370tlr (by decide +kernel) c2370tll_closed c2370tlr_closed
theorem c2370trl_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370trl.values = true := by
  decide +kernel
theorem c2370trr_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370trr.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3855) c2370trl c2370trr (by decide +kernel) c2370trl_closed c2370trr_closed
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 7721509437
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc03433cd3cfc400f10cfc7f3f13c0c4f33cfccf3f0f0000c0f0f00ccf3f031
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33cf0fe3fcfbff3efc3fbf03e03cf8303efcf37f0323c0f83f3e
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 7721517437
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc400f10fcf0f0313f0c4f3f03ffc0f0f0000c00c303f3c0333c
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33cffcf0f0f80f0f3c33ff3f2fffcbfc320ff37f032ffcc8303e
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 7721557437
noncomputable def c2373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30f8ccffff43fd3ff7c32f0c4f3cfcf3cf000c0cf00cf00f1
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2373t⟩
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  decide +kernel
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 7721589437
noncomputable def c2374t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33ff0320c0f80ffe3c0c400f1000c0f0f00ccf033fd
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2374t⟩
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374t.values = true := by
  decide +kernel
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 7721445457
noncomputable def c2375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc3ef3c7c32f0fbc3103c4f3c00c033cfcf0cf1
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2375t⟩
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  decide +kernel
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 7721477477
noncomputable def c2376tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x14929a28a550052616400006955800000568a8d27490000000a28a2954000014901a28a5500000000a8e330f140000050001d2749000000238e3303000000000000000c0000000078e3303000000000078cc3c50000014a2a349d24
noncomputable def c2376tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x238cc0c50100000028a2951404014985a29a29578000149000000140400000000000c50100000568a28a55e0014984001a2957814985968a29a5560526164068a6955814985929a29a5560014984a29a29578
noncomputable def c2376tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 371008527070041432) c2376tlll c2376tllr
noncomputable def c2376tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x14985a29a55e6500014901a2954214000524a8e38e1310052610006957994014984a29a55e6500014901a28a84a4000524a68a2a12900000568a2957894000524a28a2a12900014968a28a84a400052401e38e131
noncomputable def c2376tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x14984a28a2a32a00526168a28a8ca800001400000090e0000051e38cc243800001638e33090e14985901a2a35a34526164a68a8d68d1498590000075a34526164a28a8d68d14985968a2a35a34014914000000702
noncomputable def c2376tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 90479536722053) c2376tlrl c2376tlrr
noncomputable def c2376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 43631595541) c2376tll c2376tlr
noncomputable def c2376trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x575a28a8e34a00015d01a2a38d2800003da2a38e33200015d0000078d28000574a28a8e34a00526168a68a8ca800003c00078e33200526129a28a8ca8014984001a2a32a00526128a68a8ca800003ca2a38e332
noncomputable def c2376trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x40a28a28a5700001068a28a295c985958000001a1f0000000078e330fc000000a8e38cc3f00526128a8e36638014985a2a38d98e00000528a28a2558000015a28a289560052610001e3663800052400001d217
noncomputable def c2376trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 95977095095114) c2376trll c2376trlr
noncomputable def c2376trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1400078cc7700000528a8e331dc526179a28a68a5714985e01a29a295c526178a68a68a5700525068a68a295c526178000068a5700015e29a28a295c014940001a28a5700525028a68a295c526178a28a68a57
noncomputable def c2376trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x985958a29a29a8f26165668a68a6a3c985958068a29a8f26165629a28a6a3c985958001a29a8f00014929a2a34a1c985958a28a29a8f00014928a2a34a1c000525a28a8d28700014901a2a34a1c985959a28a29a8f
noncomputable def c2376trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1486767049847) c2376trrl c2376trrr
noncomputable def c2376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 96209022913111) c2376trl c2376trr
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5796901935031082) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 4 6 0x2a38e368a8e328a8e30078e329a2a301a2a368a2a328a2a30001e329a29a01a29a68a29a28a29a00001a8e38cc1e38cc68a68a28a68a00068a29a28a01a28a68a28a28a28a000007000000), (unpackWindows 5 4 6 0x5261149859000149000005000000), c2376t⟩
theorem c2376tlll_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376tlll.values = true := by
  decide +kernel
theorem c2376tllr_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376tllr.values = true := by
  decide +kernel
theorem c2376tll_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 371008527070041432) c2376tlll c2376tllr (by decide +kernel) c2376tlll_closed c2376tllr_closed
theorem c2376tlrl_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376tlrl.values = true := by
  decide +kernel
theorem c2376tlrr_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376tlrr.values = true := by
  decide +kernel
theorem c2376tlr_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 90479536722053) c2376tlrl c2376tlrr (by decide +kernel) c2376tlrl_closed c2376tlrr_closed
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 43631595541) c2376tll c2376tlr (by decide +kernel) c2376tll_closed c2376tlr_closed
theorem c2376trll_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376trll.values = true := by
  decide +kernel
theorem c2376trlr_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376trlr.values = true := by
  decide +kernel
theorem c2376trl_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 95977095095114) c2376trll c2376trlr (by decide +kernel) c2376trll_closed c2376trlr_closed
theorem c2376trrl_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376trrl.values = true := by
  decide +kernel
theorem c2376trrr_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376trrr.values = true := by
  decide +kernel
theorem c2376trr_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1486767049847) c2376trrl c2376trrr (by decide +kernel) c2376trrl_closed c2376trrr_closed
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 96209022913111) c2376trl c2376trr (by decide +kernel) c2376trl_closed c2376trr_closed
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 3) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5796901935031082) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 7721509477
noncomputable def c2377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32f337fcdf037cf1ffc7f0dfcc7f3cf0c433c00c03303cf00f1
noncomputable def c2377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fcfefffbccf3cf8c3ef0f8ff233cbcf2ffcbf3e
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2377t⟩
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  decide +kernel
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 7721517477
noncomputable def c2378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4f3cfcf3c3130f3c3c00c033000f033c
noncomputable def c2378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32ff34c32f0cbf0df3c7ff1f037ccd
noncomputable def c2378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2378tll c2378tlr
noncomputable def c2378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff8f3efcfbcfeffc8c3e33cbcf23fcbc3e
noncomputable def c2378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cff03cf0ffc3cccf
noncomputable def c2378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2378trl c2378trr
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2378t⟩
theorem c2378tll_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tll.values = true := by
  decide +kernel
theorem c2378tlr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tlr.values = true := by
  decide +kernel
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2378tll c2378tlr (by decide +kernel) c2378tll_closed c2378tlr_closed
theorem c2378trl_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378trl.values = true := by
  decide +kernel
theorem c2378trr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378trr.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2378trl c2378trr (by decide +kernel) c2378trl_closed c2378trr_closed
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 7721557477
noncomputable def c2379tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2a775003b68cc00005ef7aaca400005000eeca42a775000168cc0000001faa6940000000000180000003f7aa18000000ef7aa18000000ef7aa694
noncomputable def c2379tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3281000a9ef7aa6ec000a9000002810153bef7aacd42a775ef7b68cc0153b003aacd40153b077aacd4000a9077aa6ec
noncomputable def c2379tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 747071031961804) c2379tlll c2379tllr
noncomputable def c2379tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2a775ef7bd9f52a775003bd9f52a775077bd9f52a775000079f5000a901fbdda9000a9077bdda9000a9ef7bdda92a7750001d9f5
noncomputable def c2379tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd077bdeaa0152d003bdeaa2a779003bdeaa2a7790001deaa000050000048e000053f7aa48e00005ef7aa48e0000d000fdeaa
noncomputable def c2379tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23248657974146) c2379tlrl c2379tlrr
noncomputable def c2379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4015272577) c2379tll c2379tlr
noncomputable def c2379trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x4eeb10001deda2a779ef7bdeaa000b900007eba4eeb100000eda0152def7bdeaa000b9077bdeaa2a779077bdeaa0000def7bdeaa000b9ef7bdeaa
noncomputable def c2379trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4eeb300000b1f0153bef7bdaf6000a9000077170153b003bdaf64eeb1077bdeda4eeb1ef7bdeda0153b000fdaf60153b077bdaf6
noncomputable def c2379trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1388343887388378) c2379trll c2379trlr
noncomputable def c2379trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5000fd5672a775077bd5472a775ef7bd5472a7750001d547000a9077bd53700000ef7bd537000a9ef7bd5372a775003bd547
noncomputable def c2379trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4eeb3ef7bdb774eeb3003bdb774eeb3077bdb774eeb300000b770153b077bd56700005ef7bd5670153bef7bd5674eeb30001db77
noncomputable def c2379trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23343151175015) c2379trrl c2379trrr
noncomputable def c2379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33281335) c2379trl c2379trr
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23283143270058) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0xef7bd077bd01fbd003bd000fd0001def7aa3f7aa0000700000), (unpackWindows 5 4 5 0x153b2a775000a90000500000), c2379t⟩
theorem c2379tlll_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379tlll.values = true := by
  decide +kernel
theorem c2379tllr_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379tllr.values = true := by
  decide +kernel
theorem c2379tll_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 747071031961804) c2379tlll c2379tllr (by decide +kernel) c2379tlll_closed c2379tllr_closed
theorem c2379tlrl_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379tlrl.values = true := by
  decide +kernel
theorem c2379tlrr_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379tlrr.values = true := by
  decide +kernel
theorem c2379tlr_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23248657974146) c2379tlrl c2379tlrr (by decide +kernel) c2379tlrl_closed c2379tlrr_closed
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4015272577) c2379tll c2379tlr (by decide +kernel) c2379tll_closed c2379tlr_closed
theorem c2379trll_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379trll.values = true := by
  decide +kernel
theorem c2379trlr_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379trlr.values = true := by
  decide +kernel
theorem c2379trl_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1388343887388378) c2379trll c2379trlr (by decide +kernel) c2379trll_closed c2379trlr_closed
theorem c2379trrl_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379trrl.values = true := by
  decide +kernel
theorem c2379trrr_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379trrr.values = true := by
  decide +kernel
theorem c2379trr_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23343151175015) c2379trrl c2379trrr (by decide +kernel) c2379trrl_closed c2379trrr_closed
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33281335) c2379trl c2379trr (by decide +kernel) c2379trl_closed c2379trr_closed
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 3) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23283143270058) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 7721589477
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbffdf0cbf3dffc7c3df3f40f1f0c7f313cf00300cc033cfcf3cf1
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf3ffbffef33ccfe3cfbf3e30fbcf23fcbff2f0fbcfe
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 7721597477
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32f3f7ffdf0f7cf1ffc7f3dfcc7f3cf0c433c00c03303cf00f1
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fcfefffbccf3cf8c3ef0f8ff233cbcf2ffcbf3e
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 7785445497
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7f3cf0c40f10cf333c00c3030c0f0f3c
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf330fcc3333fc3ef3c7c3230f8c03
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 7913445497
noncomputable def c2383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcc3333cc3ef0cb03e330c0f130c7c313cf00300cf333cfcf30f1
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2383t⟩
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  decide +kernel
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 8105445497
noncomputable def c2384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30f8cc3f30fc3103c4f3c00c033cfcf3c32
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2384t⟩
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  decide +kernel
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 8233445497
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cf1f3c7f3c00c033c3cf3c31
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcc3333ff3ef0f833e3cf8cc3
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 8297445497
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfcbf0f2ff3cbf332fc0cbfc32ffcc8ff313f0c4f3310fcf00030030f0333c3c0c400f1
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3f33cf3cf0fc3c0c0f0cc3cf0cf3cf0cf0c33f30c33030c0f83c3e0fc0cffc3
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 8553445497
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccf330fbc3ef3cfc3103c4f3c00c033cfcf3c32
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 8617445497
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333ccf330fbc33f3cc0f1fcf3c310cf003030f3c3c3cf3c32
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 8745445497
noncomputable def c2389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff3ccccf30f80f1f0c8cf3fff03fc3ff0f3c00c033cfcf3c31
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2389t⟩
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  decide +kernel
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 7721477537
noncomputable def c2390tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c43f3c00fc0333c033f0fc303ccc0f030000c030300f0c0ff30
noncomputable def c2390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc32fccc8ffcd3f334f3cdfc0c830cd3c3340ff13fcc400f1003343ccd
noncomputable def c2390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2390tll c2390tlr
noncomputable def c2390trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3303cc00f0fff8000ff003c303e0f0fbf3f2fc3cbfcf2fffc833fe
noncomputable def c2390trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f3cffcf3f33fc3cf3cf3fc0cf3c33ccf0f30c3fc30ff3c3fcccf
noncomputable def c2390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248847) c2390trl c2390trr
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2390t⟩
theorem c2390tll_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tll.values = true := by
  decide +kernel
theorem c2390tlr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tlr.values = true := by
  decide +kernel
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2390tll c2390tlr (by decide +kernel) c2390tll_closed c2390tlr_closed
theorem c2390trl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trl.values = true := by
  decide +kernel
theorem c2390trr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trr.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248847) c2390trl c2390trr (by decide +kernel) c2390trl_closed c2390trr_closed
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 7721509537
noncomputable def c2391tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00c00f00fc0f3c
noncomputable def c2391tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c43f1ffc7f313ff3ffcf0c40f1
noncomputable def c2391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2391tll c2391tlr
noncomputable def c2391trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbf32f337fcdf0cbcf2
noncomputable def c2391trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe33fbcfe3ff8ccf
noncomputable def c2391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2391trl c2391trr
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2391t⟩
theorem c2391tll_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tll.values = true := by
  decide +kernel
theorem c2391tlr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tlr.values = true := by
  decide +kernel
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2391tll c2391tlr (by decide +kernel) c2391tll_closed c2391tlr_closed
theorem c2391trl_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391trl.values = true := by
  decide +kernel
theorem c2391trr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391trr.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2391trl c2391trr (by decide +kernel) c2391trl_closed c2391trr_closed
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 7721517537
noncomputable def c2392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f033c3cf3f3c00f0c3c00c00f00fc3c3c
noncomputable def c2392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f310ff0ffcfff00f1
noncomputable def c2392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2392tll c2392tlr
noncomputable def c2392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33f8c3ef0f8f3efccbcf2f337fcdf0cbff2
noncomputable def c2392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3ffbffe303ff0f
noncomputable def c2392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2392trl c2392trr
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2392t⟩
theorem c2392tll_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tll.values = true := by
  decide +kernel
theorem c2392tlr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tlr.values = true := by
  decide +kernel
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2392tll c2392tlr (by decide +kernel) c2392tll_closed c2392tlr_closed
theorem c2392trl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392trl.values = true := by
  decide +kernel
theorem c2392trr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392trr.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2392trl c2392trr (by decide +kernel) c2392trl_closed c2392trr_closed
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 7721557537
noncomputable def c2393tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fc033f0f33c0fcf0ff3c3c0f0fc3c000c003f003fc0333c
noncomputable def c2393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd3fff40ff13c3f4fcfd3ccc4ff3100ff0f0313f0c400f1
noncomputable def c2393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c2393tll c2393tlr
noncomputable def c2393trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe0fffbfff20c0f83c3efc3cbfcf2ff0cbf332ffccbf3f2
noncomputable def c2393trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ffccf3cf3ff3cf3c33ff0cfff03ff30fffc3cfccf
noncomputable def c2393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c2393trl c2393trr
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2393t⟩
theorem c2393tll_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tll.values = true := by
  decide +kernel
theorem c2393tlr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tlr.values = true := by
  decide +kernel
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c2393tll c2393tlr (by decide +kernel) c2393tll_closed c2393tlr_closed
theorem c2393trl_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393trl.values = true := by
  decide +kernel
theorem c2393trr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393trr.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c2393trl c2393trr (by decide +kernel) c2393trl_closed c2393trr_closed
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 7721589537
noncomputable def c2394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00c00f00fc0f3c
noncomputable def c2394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c43f1ffc7f313ff3ffcf0c40f1
noncomputable def c2394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2394tll c2394tlr
noncomputable def c2394trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbf32f3f7ffdf0cbcf2
noncomputable def c2394trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe33fbcfe3ff8ccf
noncomputable def c2394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2394trl c2394trr
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2394t⟩
theorem c2394tll_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tll.values = true := by
  decide +kernel
theorem c2394tlr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tlr.values = true := by
  decide +kernel
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2394tll c2394tlr (by decide +kernel) c2394tll_closed c2394tlr_closed
theorem c2394trl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394trl.values = true := by
  decide +kernel
theorem c2394trr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394trr.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2394trl c2394trr (by decide +kernel) c2394trl_closed c2394trr_closed
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 7721597537
noncomputable def c2395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00c00f00fc0f3c
noncomputable def c2395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c43f1ffc7f313ff3ffcf0c40f1
noncomputable def c2395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2395tll c2395tlr
noncomputable def c2395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbf32f3f7ffdf0cbcf2
noncomputable def c2395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe33fbcfe3ff8ccf
noncomputable def c2395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2395trl c2395trr
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2395t⟩
theorem c2395tll_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tll.values = true := by
  decide +kernel
theorem c2395tlr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tlr.values = true := by
  decide +kernel
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2395tll c2395tlr (by decide +kernel) c2395tll_closed c2395tlr_closed
theorem c2395trl_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395trl.values = true := by
  decide +kernel
theorem c2395trr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395trr.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2395trl c2395trr (by decide +kernel) c2395trl_closed c2395trr_closed
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 7721469557
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3334cccdcc3c700f10c3c40ccdfc0c7f33c3c0c7333c000c0333c3ccf000f1
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33cc33e00cfb033ef0cfbf0320c0f8fccd0f3373ccdff334f03e
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 7721477557
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc32fccc80ccd3fcc400f1fc0c8f0313f0c4333c000c00c300fcf0f331
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf03c3cf0cf3f33c303e0f0fbf3f2fc3cbfcf2fffc8030f
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 7721557557
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc32fccc80cfd3fcc400f1fc0c8f0313f0c4333c000c00c3c0fcf0f331
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0fc3cf0cf3f33c303e0f0fbf3f2fc3cbfcf2fffc8330f
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 7721453577
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f10cfc4f3f13c3c7f031003c7f0f1fccf0333c3ccf0c0f0000c3c030f03c0f031
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cf3f3f80cfe0f3fbfcfe3c3f8303efc0fbf30d0cc34f30dfc0cbf0fe
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 7721461577
noncomputable def c2400t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333f8f0cfcc0fbf0320c0f80cfe0cc3400f1303c7333c000c0333c3c0c7330d
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c2400t⟩
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400t.values = true := by
  decide +kernel
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 7721501577
noncomputable def c2401tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x310fcf0ff3cffcf0f33c000c003300ccf3f33c
noncomputable def c2401tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f13fcc7ff31003c4f331fc0c4fc31ff0c7f331
noncomputable def c2401tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c2401tlll c2401tllr
noncomputable def c2401tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d3ffc7fff100034f3f1033c4fcf1ff3c7f3f1
noncomputable def c2401tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d0cc34f30dfcc34fc0dfc0340c0d0f037fc0d
noncomputable def c2401tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2401tlrl c2401tlrr
noncomputable def c2401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2401tll c2401tlr
noncomputable def c2401trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc320c0cbf0320f0cbf3cdffc37f0cdff337ffcd
noncomputable def c2401trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3e0c0fbf03e0f0fbf3f2ffccbf0f2ff3cbfff2
noncomputable def c2401trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2401trll c2401trlr
noncomputable def c2401trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fe0f3f8fcfeff3fbf0fefccf83f3effcf80cfe
noncomputable def c2401trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf3cf3ff3cf3ff3cfccf0033cf0cffc33ffccf
noncomputable def c2401trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c2401trrl c2401trrr
noncomputable def c2401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c2401trl c2401trr
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2401t⟩
theorem c2401tlll_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tlll.values = true := by
  decide +kernel
theorem c2401tllr_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tllr.values = true := by
  decide +kernel
theorem c2401tll_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c2401tlll c2401tllr (by decide +kernel) c2401tlll_closed c2401tllr_closed
theorem c2401tlrl_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tlrl.values = true := by
  decide +kernel
theorem c2401tlrr_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tlrr.values = true := by
  decide +kernel
theorem c2401tlr_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2401tlrl c2401tlrr (by decide +kernel) c2401tlrl_closed c2401tlrr_closed
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2401tll c2401tlr (by decide +kernel) c2401tll_closed c2401tlr_closed
theorem c2401trll_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401trll.values = true := by
  decide +kernel
theorem c2401trlr_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401trlr.values = true := by
  decide +kernel
theorem c2401trl_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2401trll c2401trlr (by decide +kernel) c2401trll_closed c2401trlr_closed
theorem c2401trrl_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401trrl.values = true := by
  decide +kernel
theorem c2401trrr_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401trrr.values = true := by
  decide +kernel
theorem c2401trr_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c2401trrl c2401trrr (by decide +kernel) c2401trrl_closed c2401trrr_closed
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c2401trl c2401trr (by decide +kernel) c2401trl_closed c2401trr_closed
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 7721517577
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc32fccc83f0d003c4330dfc0c8fc313ccc43f3c000c0333c3c0c4ff31
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0303cf0cf3f33c303e0f0fbf3f2fc3cbfcf2fffc80cfe
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 7721533577
noncomputable def c2403tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf0333c3ccf3f0f0000c3f0303c3c3f03c
noncomputable def c2403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f4f33dfccf7f03dfc3f0f031003c4333d
noncomputable def c2403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c2403tll c2403tlr
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33ff3fe3c33c33fe3f3fbfcfe3cff80cfe3c3fbf0fefc0c833fd3cff7f3fd0c0f83cfe
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2403t⟩
theorem c2403tll_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tll.values = true := by
  decide +kernel
theorem c2403tlr_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tlr.values = true := by
  decide +kernel
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c2403tll c2403tlr (by decide +kernel) c2403tll_closed c2403tlr_closed
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 7721541577
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400f13c3c7f0f1fccf0f031000c0333c3ccf3f031
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33cfcfeff3f8f0cffc0f80cfefccf7f0320c0f83cfe
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 7721581577
noncomputable def c2405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f4fcfd3c3f4f33d0c3f40cfd3c0f403f103fc4f031000c0333c003c4333d
noncomputable def c2405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffe3c33c3cfe0c3f80cfe0cff8fffdfc0c80ffd0cff4f3fd0fff4303e
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2405t⟩
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tl.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tr.values = true := by
  decide +kernel
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 7721589577
noncomputable def c2406t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cffc0c8303e033f800f1000c0333c3c0c4333d
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2406t⟩
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406t.values = true := by
  decide +kernel
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 7721597577
noncomputable def c2407tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040002ec328101520000a0731cd976ac4cc7203bab323998000281cc72e5dab10002d976aa42a72e5dab100005976180000000006000003976180000a03baa90a9cd976ac4
noncomputable def c2407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x152bb2f365398aecbcd94e62772f367316d9765d50152772f3663989dcbcd9001b65d9754a96b9765d5cc5ae5d975731680ee5d58e62001f2e400680ee5d5001ae5d9754a96d9765d5
noncomputable def c2407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1346606496953) c2407tll c2407tlr
noncomputable def c2407trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a7365da2bb31cd9768ae2a72e5da2b8a9c80ee8aecc7203ba2bb31cb9768ae0000bb55a58002d97648e00007755a58002800048e2a4a0000e0b3328000382000ae5d923b31c800099e
noncomputable def c2407trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1398aecbb378e62bb2ecdc0002ecbb374e62772ecde3989dcbb370152bb2ecdc05480077178e66001dc5d398aed56e68e627755b98054aed56e68e62bb55b980001dcbb37
noncomputable def c2407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1346637747942) c2407trl c2407trr
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446167162073) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x165d9cbb00ee5d96772c0038000), (unpackWindows 8 3 5 0xcc7254e6399c7314e6202a40028000), c2407t⟩
theorem c2407tll_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tll.values = true := by
  decide +kernel
theorem c2407tlr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tlr.values = true := by
  decide +kernel
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1346606496953) c2407tll c2407tlr (by decide +kernel) c2407tll_closed c2407tlr_closed
theorem c2407trl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trl.values = true := by
  decide +kernel
theorem c2407trr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trr.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1346637747942) c2407trl c2407trr (by decide +kernel) c2407trl_closed c2407trr_closed
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446167162073) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 7721445597
noncomputable def c2408tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x173780002819ae6c8b22b26b980ec8bc01520000a04002b22c8a400000000600000322c180000a03b2290a99b22c8ac
noncomputable def c2408tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4cd716466c57359d919b1015316466c40549d919b10001160ca0533580079b15cd6001e6c53359d919b1
noncomputable def c2408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2408tll c2408tlr
noncomputable def c2408trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b9b22c5c62a6603b171a6b980ec5c62a66c8b1718002b22c48e2a4a0000e0a6f28000382000a000123a6b9800079e
noncomputable def c2408trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5cd7164593c054c59164f4cd7164593d3359d9164f5cde001d85c0001d916170001164585d7359d9164f
noncomputable def c2408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682826263) c2408trl c2408trr
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594982209969) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22c89d91645803b00038000), (unpackWindows 8 3 5 0x9ae654cd737ae6b4cd602a40028000), c2408t⟩
theorem c2408tll_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tll.values = true := by
  decide +kernel
theorem c2408tlr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tlr.values = true := by
  decide +kernel
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2408tll c2408tlr (by decide +kernel) c2408tll_closed c2408tlr_closed
theorem c2408trl_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408trl.values = true := by
  decide +kernel
theorem c2408trr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408trr.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682826263) c2408trl c2408trr (by decide +kernel) c2408trl_closed c2408trr_closed
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594982209969) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 9001453217
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f1c3c3c3100c303003c00f1
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccfef3f8ccff0c8c3e0c34f0dfc37c3e
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 9385509217
noncomputable def c2410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcbccdff34f0df03430dfc37cf1fcc40f1f0c40300cc0c313cc7ff1
noncomputable def c2410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf030fcfefff8ccf3cf8c3ef0fbff2fccbcf200fbf3e
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2410t⟩
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tl.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tr.values = true := by
  decide +kernel
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 10025509217
noncomputable def c2411tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c3100c03f030c4f31
noncomputable def c2411tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcbccdff34f0dffc7c0d0c37f0d
noncomputable def c2411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2411tll c2411tlr
noncomputable def c2411trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cf803efccbcf2ffc8c3e
noncomputable def c2411trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0f3f3f8ffefff8ccf
noncomputable def c2411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2411trl c2411trr
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2411t⟩
theorem c2411tll_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tll.values = true := by
  decide +kernel
theorem c2411tlr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tlr.values = true := by
  decide +kernel
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2411tll c2411tlr (by decide +kernel) c2411tll_closed c2411tlr_closed
theorem c2411trl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411trl.values = true := by
  decide +kernel
theorem c2411trr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411trr.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2411trl c2411trr (by decide +kernel) c2411trl_closed c2411trr_closed
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 9001517217
noncomputable def c2412tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc4f33103cc4fc31000c000313c0c40331
noncomputable def c2412tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccbfc32fcccbf0320cc343f0d0c0c83c32
noncomputable def c2412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2412tll c2412tlr
noncomputable def c2412trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f83ff2fffc833f2fc3c83cf2ff3cbf3f2
noncomputable def c2412trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf03f3cfccf0303c00cf3c33c03cf
noncomputable def c2412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c2412trl c2412trr
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2412t⟩
theorem c2412tll_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tll.values = true := by
  decide +kernel
theorem c2412tlr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tlr.values = true := by
  decide +kernel
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2412tll c2412tlr (by decide +kernel) c2412tll_closed c2412tlr_closed
theorem c2412trl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trl.values = true := by
  decide +kernel
theorem c2412trr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trr.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c2412trl c2412trr (by decide +kernel) c2412trl_closed c2412trr_closed
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 9001533277
noncomputable def c2413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf7c3103c70f13333ccc00c0cf0f3c0c31
noncomputable def c2413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f03e30f8ccf3ff7ffdfcf43fdcff7c32
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2413t⟩
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tl.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tr.values = true := by
  decide +kernel
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 9001533297
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d30c7c3103c4ccc00c0cf0f3c3ccc
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30fb00f333fffdfcf43fd3ff7c32
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 9001589217
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c303e033f8333d000c0f031003c7f032
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 9001597217
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0ccf00f3c303e0cfc83ff23c33c30f20ccf7f03203cc400303c0c40331003c43cf2
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 10281445217
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cf3ef0f833efcfbcf1f0c80f100c3c3133c4c3e
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 11625445217
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffccbf0f2fc0cbfc32fccc8f3313fcc4f031000c00c303f0c400f1
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0fc3cf0cf3f33c00030303c303efcfcbfff20f0f8330f
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
