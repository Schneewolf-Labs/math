import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c878M : Machine 4 := unpackMachine4 16111417217
noncomputable def c878tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x168ac804000622b2012266bc456c1c99af115b00000000c8048998ed15b072663b456c1c93800018000000000600893800018000003b456c00002f115b0
noncomputable def c878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7266bc518e4044da2bc4d22663b518e5c998ed46392266bc518e53370076a25000915e28966e48003b1d0000bc518440448003b1d000801da8953374578a25
noncomputable def c878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15549969) c878tll c878tlr
noncomputable def c878trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x83b452b93370ed14ae726788add84002000048e4cdc0001238899da2b761726768add848998003759011388af1366e4e22bc4d7266000dd64899e22b761
noncomputable def c878trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x44c5789c79b9315e271e6e48000383011201da71e6e480769c7001915e234933645788d24cdcbc452b800600768d24cd801da3480448000383
noncomputable def c878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 586224814) c878trl c878trr
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2672772168781) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8af001d97888ed1c45768ac0018000), (unpackWindows 7 3 5 0xe4cc899a66e9b9202240020000), c878t⟩
theorem c878tll_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tll.values = true := by
  decide +kernel
theorem c878tlr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlr.values = true := by
  decide +kernel
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15549969) c878tll c878tlr (by decide +kernel) c878tll_closed c878tlr_closed
theorem c878trl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trl.values = true := by
  decide +kernel
theorem c878trr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trr.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 586224814) c878trl c878trr (by decide +kernel) c878trl_closed c878trr_closed
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2672772168781) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 22511417217
noncomputable def c879tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c040c0100c0403f0000c0f030033c00ff0
noncomputable def c879tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f340ccd00f3400cd00f040fc100c3430cd
noncomputable def c879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c879tll c879tlr
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc3cff0cffc333f0c0cc303f0c3fc03fe003f80cfe03fc800f2033c803f2000f80ffe
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c879t⟩
theorem c879tll_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tll.values = true := by
  decide +kernel
theorem c879tlr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tlr.values = true := by
  decide +kernel
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c879tll c879tlr (by decide +kernel) c879tll_closed c879tlr_closed
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 23791417217
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f0c0cc303f003f80332000f80cfe00c3400c100f040cf0000c0f0300300430cd
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 751577237
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc37c30d3c3040cc13f3040c013f004f030000c3c0303c03000c1
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3cfc33e0c0cf3033000fbc03ecc3340332f0cc8033e
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 2) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 751577257
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33070cc10030700c1f03040c01c3004f00c000c0f030f0007cc01
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc30f3c00f8033ec0cf80332c0cc830cd00c37030dc00c8003e
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249025) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249025) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 751577277
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c3430cd03304fcc100c34fc0100304f00c000c0f03003004f0c1
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3cfc33e0c0cf3033000fbc03ef00c80332f0cc8033e
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 2) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 751577337
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc0320cc8ccd030430d3f3403e
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 751577357
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30400df333fcc0007ff0f033f3000c3c30f3c3f0c
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc0320cc8ccd0c34f0d3f3403e
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 751577377
noncomputable def c886tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf333cf000c3c30fcc3ff0
noncomputable def c886tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0d030400d303430d
noncomputable def c886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c886tll c886tlr
noncomputable def c886trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf83323f37fcd00c803e
noncomputable def c886trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff3330cfc333ccccf3
noncomputable def c886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c886trl c886trr
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c886t⟩
theorem c886tll_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tll.values = true := by
  decide +kernel
theorem c886tlr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tlr.values = true := by
  decide +kernel
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c886tll c886tlr (by decide +kernel) c886tll_closed c886tlr_closed
theorem c886trl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886trl.values = true := by
  decide +kernel
theorem c886trr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886trr.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c886trl c886trr (by decide +kernel) c886trl_closed c886trr_closed
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 751577437
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0307ffc000400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f3300c8fcdff34ccd3c37f0df334332
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 751577457
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff304030d03304f0c1fc304fcc1ff0040c013f004f03c000c0f030fc00400c1
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3cc3cc303300cfbc33ecc0cfc332000fbc0320c33730cd00ccbc03e
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 2) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 751577477
noncomputable def c889tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5e6eee6a6e179b8f9a9b8866e3e6a6e179bcf959b85e6eee566e219bbb959b8866f3e566e179b8f959b85e6e001e6e219b80079b85e6e00016300000000180235200006017948000180866e000163219b8f959b8
noncomputable def c889tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x179bcf9a5cc5e6eee6973219bbb9a5cc5e6e3e6973179bcf955cc866f3e5573219b8f9a5cc5e6eee5573179b8f955cc866e3e5573179b80075cc5e6f3e6a6e219bcf9a9b8866e001d73219bbb955cc
noncomputable def c889tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2309546944952) c889tlll c889tllr
noncomputable def c889tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x179bbb9a72d5e6e3e69cb619b8f9a72d5e6f3e55cb579bbb9572d866eee55cb619bcf9572d5e6e3e55cb579b800772d866e001dcb40468003e250000000c8040000f9a811baf2000f89619b8f9572d
noncomputable def c889tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ebc80f3e5dbaf3cd3b97410cf34ee5dbaf3cabb976ebc80eee5d043203bb97410cf2aee5d0000ee6a1040003b9584100013e56104002007cd355e6f3e69cb619bcf9a72d00003e561040004f9a841
noncomputable def c889tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2309546944301) c889tlrl c889tlrr
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2309567915468) c889tll c889tlr
noncomputable def c889trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcdd7a9f3597375d67cd65002159f35973759e7cd65cdd7a77359400869dcd65002079f3597375d5dcd65cdd677735940081ddcd650433cd4f976ebcf2b3e5d0433cacf976ebcf353e5dcdd601f359400855dcd65
noncomputable def c889trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8567ccd6002079f335b375d67ccd60021a77335800855dccd6cdd7a77335b3759e7ccd600207773358008007ccd6cdd6777335b3758000c9ecdd60000e08002000068ecdd601f335b375d5dccd6
noncomputable def c889trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2259144037) c889trll c889trlr
noncomputable def c889trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x86a7caea002159f2bab375ea7caea002079f2ba800869dcaeacdd679f2bab375d67caea00215772ba80081ddcaeacdd75772ba8008007caea0021a9f335b375807caeacdd67772bab375e9dcaea
noncomputable def c889trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x10cf353bf30433cacefceebcf353bf3043203cefcc10cf34ebf3baf203cefceebcf2b3bf30433cabafcc10c80eebf3baf3cabafcc10c8003bf3baf2000120eebc8003bf3baf203bafceebcf34ebf3
noncomputable def c889trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18924700803) c889trrl c889trrr
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3536346139862) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72075918941) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x353e567c3cf9a772aee1ddc00f93e69dcd0f9a9f2aee547caf353e56603cf9a772ae01dc001c0018000), (unpackWindows 9 3 5 0x219baf30cdd79b8010011b9bac0020000), c889t⟩
theorem c889tlll_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tlll.values = true := by
  decide +kernel
theorem c889tllr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tllr.values = true := by
  decide +kernel
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2309546944952) c889tlll c889tllr (by decide +kernel) c889tlll_closed c889tllr_closed
theorem c889tlrl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tlrl.values = true := by
  decide +kernel
theorem c889tlrr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tlrr.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2309546944301) c889tlrl c889tlrr (by decide +kernel) c889tlrl_closed c889tlrr_closed
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2309567915468) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trll_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trll.values = true := by
  decide +kernel
theorem c889trlr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trlr.values = true := by
  decide +kernel
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2259144037) c889trll c889trlr (by decide +kernel) c889trll_closed c889trlr_closed
theorem c889trrl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trrl.values = true := by
  decide +kernel
theorem c889trrr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trrr.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18924700803) c889trrl c889trrr (by decide +kernel) c889trrl_closed c889trrr_closed
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3536346139862) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72075918941) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 751577497
noncomputable def c890tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa6ba8ea2c1d7a807a8b0aa6ba66a2c1d7ae99a8b0aa6a0001231d7a800048c00000000602a93800018022ce0000602a9a807a8b0
noncomputable def c890tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd52000f474000000320100003d61c453548003d1d75eba669312a9aea3a4c4aa6a01e9311d7a807a4c4aa6ba669311d7aea3a4c4
noncomputable def c890tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2025859557552) c890tlll c890tllr
noncomputable def c890tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11d4dce4002007ac2d00003d4dce4000335373975eba669896a9aea3a625aa6a01e9895d7a807a625aa6ba669895d7aea3a625
noncomputable def c890tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f54c74cd55bd52cd335540ebb34cd554d531d335540eb8f4cd5500011d61ce53548f4cd55bd523d33555354b34cd55
noncomputable def c890tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53839673) c890tlrl c890tlrr
noncomputable def c890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656279837) c890tll c890tlr
noncomputable def c890trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1da66b175354c751d55bd531d475540ebc751d554d52cd47556f54b351d554d523d47556f548f51d5503ae3d475540ebb351d55
noncomputable def c890trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1160000e0c0076a3a9e24d520000e0ef548000383001da8eaf38007007a9e200080001638007007abce001da66af38007699a9e2
noncomputable def c890trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1990437981) c890trll c890trlr
noncomputable def c890trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd531d32baef54b34caeb03aecd32bad354c74caebbd523d32bac0eb8f4caebbd52000ebac0eb8003aeb4d523d32bad354b34caeb
noncomputable def c890trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xebc751aeb03aecd46bad354c751aebbd531d46bad354b351aeb4d523d46baef548f51aeb03ae3d46baef54b351aeb
noncomputable def c890trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63291312875) c890trrl c890trrr
noncomputable def c890tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328352869099) c890trl c890trr
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63291313493) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a8eb4cd007a8ea2cd447a8c74c66983d300018000), (unpackWindows 9 3 5 0x1d775eb54d4007008bbd529aa40020000), c890t⟩
theorem c890tlll_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tlll.values = true := by
  decide +kernel
theorem c890tllr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tllr.values = true := by
  decide +kernel
theorem c890tll_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2025859557552) c890tlll c890tllr (by decide +kernel) c890tlll_closed c890tllr_closed
theorem c890tlrl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tlrl.values = true := by
  decide +kernel
theorem c890tlrr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tlrr.values = true := by
  decide +kernel
theorem c890tlr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53839673) c890tlrl c890tlrr (by decide +kernel) c890tlrl_closed c890tlrr_closed
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656279837) c890tll c890tlr (by decide +kernel) c890tll_closed c890tlr_closed
theorem c890trll_closed : every (GhostNGram.checkLocal c890M c890S 2) c890trll.values = true := by
  decide +kernel
theorem c890trlr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890trlr.values = true := by
  decide +kernel
theorem c890trl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1990437981) c890trll c890trlr (by decide +kernel) c890trll_closed c890trlr_closed
theorem c890trrl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890trrl.values = true := by
  decide +kernel
theorem c890trrr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890trrr.values = true := by
  decide +kernel
theorem c890trr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63291312875) c890trrl c890trrr (by decide +kernel) c890trrl_closed c890trrr_closed
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328352869099) c890trl c890trr (by decide +kernel) c890trl_closed c890trr_closed
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63291313493) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 751577557
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf30cc803e3334fcd00c833e
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 751737217
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf83033033c803f203fc8030d0c3340c01000c0f030003040332
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 751897257
noncomputable def c893tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc01fcc300c01c3007330c000c0f0300cc30f30c
noncomputable def c893tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30dc0304c0c1f0307fc010f0073c013f00400c1
noncomputable def c893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248833) c893tll c893tlr
noncomputable def c893trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ec0cc8c332f0ccb30cd30c37c30d0c3340332
noncomputable def c893trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3ccccf30c0cc0cf3c33cfccf3
noncomputable def c893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c893trl c893trr
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c893t⟩
theorem c893tll_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tll.values = true := by
  decide +kernel
theorem c893tlr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tlr.values = true := by
  decide +kernel
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248833) c893tll c893tlr (by decide +kernel) c893tll_closed c893tlr_closed
theorem c893trl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893trl.values = true := by
  decide +kernel
theorem c893trr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893trr.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c893trl c893trr (by decide +kernel) c893trl_closed c893trr_closed
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 2) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 751897277
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33730cd00c37fc0100307c30d03004f0ccfc330330c000c0f030fcc30fc01
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfccfcf3ff3cf33f3cc0cfc03e0c0cfc0f2f0cc8c0f2000f80cf3
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 751897337
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc0007f0cf030f0cf333ff00033f3000c3c30f3c0c0c
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff330ccf3303cc33200f8fcd0c34ccd00c833e
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 751897457
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c100c37fc0100304f0c1fccf00c01000c0f0300ccf0fc01
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3cc3033cc0cc0cf3f0cc8003e0c33730cd00ccbc03e
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 751897497
noncomputable def c897tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8e6ece327c239bcf8c9f0002201f335239b80039f08e6e3e327c00088f8ccd40022ce333508b3800018000000000602e9380001808e6e0001230008cf8ccd4
noncomputable def c897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x801f34b4000338ce45cdd2000f8740458003e1d8e6e01f189400000032010001c67080639bb2739f08e6fc64e7c239b8e739f08e6f39ce7c00000f9a711
noncomputable def c897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446923872752) c897tll c897tlr
noncomputable def c897trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x80001638007007caea002239f1994008b27c665002339f199411cb273e5d047339cf97411cf193e5d04723e3397411c8073e5d047239cf974008f19c665
noncomputable def c897trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e562ec11c8003bf3047239f2ecc11cb27cbb3047339f2ecc0007195893047201f2ecf37480003830008ce32bc80024f8caf201160000e0c11cf19cbb3
noncomputable def c897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 553175794) c897trl c897trr
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83414597) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x139f193e0e7ce33801f2739b2731ce7c64c039cf8c67183e300018000), (unpackWindows 7 3 5 0x8e639b801101179ba40020000), c897t⟩
theorem c897tll_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tll.values = true := by
  decide +kernel
theorem c897tlr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlr.values = true := by
  decide +kernel
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446923872752) c897tll c897tlr (by decide +kernel) c897tll_closed c897tlr_closed
theorem c897trl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trl.values = true := by
  decide +kernel
theorem c897trr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trr.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 553175794) c897trl c897trr (by decide +kernel) c897trl_closed c897trr_closed
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83414597) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 748865237
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc304cc1f307c0c00c3030f0c00c1
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33e00fb03e0cf8f3e
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 749025257
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c1333700100c3c30f0300c1
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 749185257
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03070c1333400100c3c30f033001
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 749345257
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c1333700100c3c30f0300c1
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 749505257
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x830233340cdc337ccd0307c0cc007c3000c0c3030330c1
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f300ccc33c3cf33e3cf803e3c0bf020cfbf3e
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 749825257
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c13307cc1f03300100c3030f0c00c1
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3e30cccf30cfb33e000803ec0f8f3e
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 749985257
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03070c1333400100c3c30f033001
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 750145257
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02f334002c0080c1c307c0c00c3c30c004ccd
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3e30cfc330cfb33ec0f8c3ef0f8f3e
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 750625257
noncomputable def c906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3fc3ff0f030cf000c0c30f0c3cf0
noncomputable def c906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf33700dc0040c1c3040cd
noncomputable def c906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c906tll c906tlr
noncomputable def c906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8c323f37fcd00cbc32
noncomputable def c906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcff3e0cfb33e3cf8c33
noncomputable def c906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c906trl c906trr
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c906t⟩
theorem c906tll_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tll.values = true := by
  decide +kernel
theorem c906tlr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tlr.values = true := by
  decide +kernel
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c906tll c906tlr (by decide +kernel) c906tll_closed c906tlr_closed
theorem c906trl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906trl.values = true := by
  decide +kernel
theorem c906trr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906trr.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c906trl c906trr (by decide +kernel) c906trl_closed c906trr_closed
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 750785257
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03070c1333700100c3c30f030c01
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33ec0c803e0cf8f3e
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 750945257
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c304ccdf33700100c3c30f0300c1
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33ef0c803e0cf8f3e
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 751105257
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c1333700100c3c30f0300c1
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 751585257
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c1333700100c3c30f0300c1
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 751905257
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0c13337ccdf03300100c3c3030300c1
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cff3e0cfb33e3cf8c33
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 749025277
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333ccf3e0cfb33efcfb0023337ccd0304030f0c3c0cc30403e
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 749185277
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c304ccdf33400100c3c30f0300c1
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 749345277
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8ccdf3340c100c3c30f0330c1
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 749505277
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30020c08ccd03370cdf337c0c0307c3000c0c3030330c1
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f300ccc33c3cf33e3cf803e3c0bf020cfbf3e
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 749825277
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc003e00cf830330030430cd000c0f0303c033c002
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 2) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 749985277
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333ccf3e00f833efcfbccd0304ccd3004030f0c3c0cf007002
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 750145277
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f33700230080c100c3c30f030ccd
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 750305277
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3fcf833e3cf8c33c008ccdf337c0c00c3c30030403e
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 750625277
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00c8f3323cf3430cdcc337f3cd00304f00cfc330f030000c33030fc3c3c0cd
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30c3cc3033cc0cf30f33fcf83f3ecfcf8033e000fbc03ef0cfbff3e
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 750785277
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13334c0100c3c30f0300c1
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 750945277
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0c80c100c3c30f0330c1
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 751105277
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333ccf3e0cfb33efcfb0323337ccd0304030f0c3c0cc30403e
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 751425277
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cdf00c830cdcc33433cd3c030f0cc000c0f0303c3c000c1
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfcf30330c3cf30f303cfbcf3ef00f8033ef0cf83033
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 751585277
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3307cc133340c100c3c30f0330c1
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33e00fb03e0cf8f3e
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 751905277
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cf8c33c0c8ccdf337c0c00c3c30030403e
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 749185297
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0c080cdc334ccdf0300c100c0c30f0c30c1
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3ec0ccc330cfb33e3c0bf0200f8f3e
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 749345297
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302c334ccdf3340c1c307c3000c0c30f0300cd
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcfb03330cc33eccfb0c2fc080c200f8f3e
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 749505297
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x302cc08ccd03370cdf337c0c0307c3000c0c3030330c1
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf330cc0f3c3ccf3efcf833efc0803eccfb033
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 749985297
noncomputable def c930tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x937d1948b07a1e01d22c093780748b07a1f46522c1e87800040c00000000601e83800018022ce0000600937800040c
noncomputable def c930tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc805e87d23444424df48d1111e87d19444424df48d22c1e87807444424de01d1110937d194444
noncomputable def c930tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2098043504816) c930tlll c930tllr
noncomputable def c930tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x126ca328f50f4328ca3d9bd0ca328f66f40e8ca3d9bd0000e8740458003a1d43d03a328f40498e8ca3d
noncomputable def c930tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x126ca468f50f43291a3d9bd0ca468f66f40e91a3d9bd11a328f4049c68ca3d43d03a468f40498e91a3d
noncomputable def c930tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1165083855421) c930tlrl c930tlrr
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1165009893917) c930tll c930tlr
noncomputable def c930trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x937d2346227a1f4651888937d1946227a1f48d1889e8780746229bd11a468f4049c691a3d000800016389378074622
noncomputable def c930trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x126000df4d0f400037d39bd0000df4e6f400003830009465273800252349ce43d00000e0c0458000383
noncomputable def c930trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537348526) c930trll c930trlr
noncomputable def c930trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1271a31f4d0f4468c7d39bd11a31f4e6f4328c7d39bd03a31f4c0498e8c7d343d0ca31f4c049b28c7d3
noncomputable def c930trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1271a45f4d0f446917d39bd11a45f4e6f432917d39bd03a45f4c0498e917d343d0ca45f4c049b2917d3
noncomputable def c930trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1165025155027) c930trrl c930trrr
noncomputable def c930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1165025134547) c930trl c930trr
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1165083875901) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x148d28ca00748d22ca44748c68c65183a300018000), (unpackWindows 8 3 5 0x12649bde87808b9bd087a00020000), c930t⟩
theorem c930tlll_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tlll.values = true := by
  decide +kernel
theorem c930tllr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tllr.values = true := by
  decide +kernel
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2098043504816) c930tlll c930tllr (by decide +kernel) c930tlll_closed c930tllr_closed
theorem c930tlrl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tlrl.values = true := by
  decide +kernel
theorem c930tlrr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tlrr.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1165083855421) c930tlrl c930tlrr (by decide +kernel) c930tlrl_closed c930tlrr_closed
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1165009893917) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930trll_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trll.values = true := by
  decide +kernel
theorem c930trlr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trlr.values = true := by
  decide +kernel
theorem c930trl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537348526) c930trll c930trlr (by decide +kernel) c930trll_closed c930trlr_closed
theorem c930trrl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trrl.values = true := by
  decide +kernel
theorem c930trrr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trrr.values = true := by
  decide +kernel
theorem c930trr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1165025155027) c930trrl c930trrr (by decide +kernel) c930trrl_closed c930trrr_closed
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1165025134547) c930trl c930trr (by decide +kernel) c930trl_closed c930trr_closed
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1165083875901) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 750785297
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0ccb0cdf3040cd33340c1c307c3000c0c30f030cc1
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcfb03330cc33eccf803e3ccbf32c0f8f3e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 750945297
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbccdc334ccd0cc80c1c307c3000c0c30f0300cd
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc33fcfb033f0cc33eccf803e33cbcf2f0f8f3e
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 751105297
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0cc80cdc334ccdf0300c100c0c30f0c30c1
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3ec0ccc330cfb33e3ccbf3200f8f3e
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 751585297
noncomputable def c934tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc1ccc30f30c00307300c000c330303c0c0f00c
noncomputable def c934tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf337cccd0f3340ccdf033430cdcc334cccd
noncomputable def c934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c934tll c934tlr
noncomputable def c934trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03330cfbc33e300cc003e0cccb33323ccc8033e
noncomputable def c934trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cfccf30f3cf30f3303cfc0f30c3ccccf3
noncomputable def c934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c934trl c934trr
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c934t⟩
theorem c934tll_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tll.values = true := by
  decide +kernel
theorem c934tlr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tlr.values = true := by
  decide +kernel
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c934tll c934tlr (by decide +kernel) c934tll_closed c934tlr_closed
theorem c934trl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934trl.values = true := by
  decide +kernel
theorem c934trr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934trr.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c934trl c934trr (by decide +kernel) c934trl_closed c934trr_closed
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 748865337
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333ccccd00f833e3033c0c00c3c3000300c1
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 748865357
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc03e0cf8c330304c0d00c3c30f030ccd
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 748865377
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff3e0cf8f3e30ccc3ef33403e0304030f0c3c0c3337c3e
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 2028865397
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f30cccf30cf803ec0fb33e33040c1c307c3000c3030f030ccd
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 10988865397
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c33e30cccf30304ccd00c3c30f03003e
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 14828865397
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc33e30cccf30304ccd00c3c30f03003e
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 18668865397
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcf330ffc33fcf8c3333cc33ef33403e0304030f0c3c0c3334f3e
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 23788865397
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf330fc33e03f8c330304ccd00c3c30f03003e
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 25068865397
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300c1f333f0c3330fccf033ff03033f3000c3c30f3c0f0c
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff30fcff300fc33f33ccf3303cc33e3f3403e30cc3f3
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 748865437
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff3e0cf8f3e30ccccdf337c3c00c3c30030403e
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 749025457
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13337c0100c3c30f0f00c1
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 749185457
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03070c1333400100c3c30f0f3c01
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33ec00803e0cf8f3e
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 749345457
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c304ccdf337c0100c3c30f0f00c1
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 749505457
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00830233340cdc337ccd0307c3cf007c3000c0c3030f30c1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f300ccc33c3cf33e3cf803e3c0bf020cfbf3e
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 749825457
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33400c10c334f0cd3c0f3f03c000c0f030fc0c3f001
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f30c0cc30f33c3ccf33e000f8033e0ccfbf33e
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 2) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 749985457
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333ccf3e00f833efcfbccd0304ccd3004030f0c3c3cf007002
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 750145457
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bccdc008c02f0040c100c3c30f0f0ccd
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 750305457
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff3e0cf8f3e30cf0023337ccdf004030f0c3c3c030403e
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 750625457
noncomputable def c953tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3ff0f0f3cfc33c3cf000c0c30f0c0ff0
noncomputable def c953tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cd03070c1f0370cd
noncomputable def c953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c953tll c953tlr
noncomputable def c953trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3efcc803e30fb332ff370320cc8f32
noncomputable def c953trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33ccf8f3efcfbc33
noncomputable def c953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c953trl c953trr
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953tll_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tll.values = true := by
  decide +kernel
theorem c953tlr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tlr.values = true := by
  decide +kernel
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c953tll c953tlr (by decide +kernel) c953tll_closed c953tlr_closed
theorem c953trl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953trl.values = true := by
  decide +kernel
theorem c953trr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953trr.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c953trl c953trr (by decide +kernel) c953trl_closed c953trr_closed
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 750785457
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03070c13334c0100c3c30f0f3c01
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 750945457
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c304ccdf337c0100c3c30f0f00c1
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33ef0c803e0cf8f3e
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 751105457
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13337c0100c3c30f0f00c1
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e00f833eccfbf3e
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
