import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part172
noncomputable def c445M : Machine 4 := unpackMachine4 4568789217
noncomputable def c445tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9ba6002aee4f79800abb99de6000ea966e98003aa53de6000ea94ee9800abb9000106c1a5400041b028100000029a56f34800018000000000601d3480001800000000ca04ee98003aa5
noncomputable def c445tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf06c1b74059c1b06dd3de63ac2ee4ee98eb0bb99ba63ac2ee67798eb0bb9000e3ac2ee4f79c1b0bb99de706c2ee4ee9c1b0bb9000f06c2ee4059c1b0bb99ba706c2ee40598eb0bb9
noncomputable def c445tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2712674544569) c445tlll c445tllr
noncomputable def c445tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x74dc000143af37000050e0000d834e0a7798eb06dd00000534e08002800050e9ba63ac1b740598eb06dd3ba63ac1b76779c1b06dd9ba706c1b74f79c1b06dd000e3ac1b74f798eb06dd
noncomputable def c445tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d3bb60d9c2bceed83670807bb60d9c274dcd83670af37360d9c22ceed836708002b60d9c201dcd836709d3b80009aa0001583607807700009aabcee00026a8b37360d9c2
noncomputable def c445tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56678430) c445tlrl c445tlrr
noncomputable def c445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024821233373) c445tll c445tlr
noncomputable def c445trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2cee01d6709d3b80759c2bcdc01d6708b3700759c274dc01d670807b80759c274ef583670807bd60d9c22cef5836709d37560d9c201dd5836708b37560d9c2bcdd583670af3bd60d9c2
noncomputable def c445trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x74dd583613af37560d84e01dd583613af3bb60d84e000b5836138b37560d84e2ceed83613af37360d84e01eed836138b37360d84e000ad836138077360d84e74dcd836139d3bb60d84e
noncomputable def c445trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3245787797954) c445trll c445trlr
noncomputable def c445trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9de6000120c003800a737bcee01d6138b3b807584e74ee01d6138ee98000483bcdc01d6138b37007584e74dc01d613af3bd60d84e2cef5836139d3bd60d84e01dc01d613807b807584e
noncomputable def c445trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf7980037579de6000dd5e7798eb07379ba63ac1cdcf798eb07379ba6000dd5e779c1b073701663ac1cde6e9c1b0737016706c1cdcee9c1b07373de706c1cdcee98eb0737
noncomputable def c445trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1008404279) c445trrl c445trrr
noncomputable def c445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33242011726) c445trl c445trr
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761321922) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xea3ac20d8560d6c1a00280018000), (unpackWindows 16 3 5 0xbceee9dcb3b80f79de67bce6e99dd3016779b9d37166e01dc001c0028000), c445t⟩
theorem c445tlll_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tlll.values = true := by
  decide +kernel
theorem c445tllr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tllr.values = true := by
  decide +kernel
theorem c445tll_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2712674544569) c445tlll c445tllr (by decide +kernel) c445tlll_closed c445tllr_closed
theorem c445tlrl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tlrl.values = true := by
  decide +kernel
theorem c445tlrr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tlrr.values = true := by
  decide +kernel
theorem c445tlr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56678430) c445tlrl c445tlrr (by decide +kernel) c445tlrl_closed c445tlrr_closed
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024821233373) c445tll c445tlr (by decide +kernel) c445tll_closed c445tlr_closed
theorem c445trll_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trll.values = true := by
  decide +kernel
theorem c445trlr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trlr.values = true := by
  decide +kernel
theorem c445trl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3245787797954) c445trll c445trlr (by decide +kernel) c445trll_closed c445trlr_closed
theorem c445trrl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trrl.values = true := by
  decide +kernel
theorem c445trrr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trrr.values = true := by
  decide +kernel
theorem c445trr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1008404279) c445trrl c445trrr (by decide +kernel) c445trrl_closed c445trrr_closed
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33242011726) c445trl c445trr (by decide +kernel) c445trl_closed c445trr_closed
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761321922) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 5208789217
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc0e33cbcf2c00f03d03cb0f100c00f100f70f2
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 5528789217
noncomputable def c447tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331ccc0f30fcc3c3000c303030c0330
noncomputable def c447tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7cf100f70f13cc7f3103c4cf1
noncomputable def c447tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c447tlll c447tllr
noncomputable def c447tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f4f3df0f433dccf7f3d
noncomputable def c447tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf203cb0f233c83f2
noncomputable def c447tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c447tlrl c447tlrr
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c447tll c447tlr
noncomputable def c447trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef3380cef038f0efc3b0ce
noncomputable def c447trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f303030f0033f3bfce000c303
noncomputable def c447trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c447trll c447trlr
noncomputable def c447trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3cc0fcf0c00fc03fc0f
noncomputable def c447trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c447trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16143) c447trrl c447trrr
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tlll_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlll.values = true := by
  decide +kernel
theorem c447tllr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tllr.values = true := by
  decide +kernel
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c447tlll c447tllr (by decide +kernel) c447tlll_closed c447tllr_closed
theorem c447tlrl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlrl.values = true := by
  decide +kernel
theorem c447tlrr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlrr.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c447tlrl c447tlrr (by decide +kernel) c447tlrl_closed c447tlrr_closed
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trll_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trll.values = true := by
  decide +kernel
theorem c447trlr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trlr.values = true := by
  decide +kernel
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c447trll c447trlr (by decide +kernel) c447trll_closed c447trlr_closed
theorem c447trrl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trrl.values = true := by
  decide +kernel
theorem c447trrr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trrr.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16143) c447trrl c447trrr (by decide +kernel) c447trrl_closed c447trrr_closed
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 5848789217
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c3f40f2c3c803dc0f40f100c0c30c3c40fd
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0f3038033cfc8ff2ffcb033
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 6168789217
noncomputable def c449tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c449tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7f310cc73313cc40f1
noncomputable def c449tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c449tlll c449tllr
noncomputable def c449tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4f3dfcf433dffc403dc0f733d
noncomputable def c449tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f23ff7ffd03c8cf2
noncomputable def c449tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c449tlrl c449tlrr
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c449tll c449tlr
noncomputable def c449trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef3380ceffc8c0e3c3b0ce
noncomputable def c449trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cf0333f3bfce00cc333
noncomputable def c449trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c449trll c449trlr
noncomputable def c449trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3cc0fcfcc00fc03fc0f
noncomputable def c449trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c449trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16143) c449trrl c449trrr
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449tlll_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlll.values = true := by
  decide +kernel
theorem c449tllr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tllr.values = true := by
  decide +kernel
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c449tlll c449tllr (by decide +kernel) c449tlll_closed c449tllr_closed
theorem c449tlrl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlrl.values = true := by
  decide +kernel
theorem c449tlrr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlrr.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c449tlrl c449tlrr (by decide +kernel) c449tlrl_closed c449tlrr_closed
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trll_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trll.values = true := by
  decide +kernel
theorem c449trlr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trlr.values = true := by
  decide +kernel
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c449trll c449trlr (by decide +kernel) c449trll_closed c449trlr_closed
theorem c449trrl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trrl.values = true := by
  decide +kernel
theorem c449trrr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trrr.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16143) c449trrl c449trrr (by decide +kernel) c449trrl_closed c449trrr_closed
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 10328789217
noncomputable def c450tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1f33c00031003c7c330000c3c030f30c3c0f0
noncomputable def c450tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c8f33d0c0c8fc3d3cfc4003d3c0f4033d
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c450tll c450tlr
noncomputable def c450trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce0f03bfc0efcc3bf00e033c8000e0c0380c0e
noncomputable def c450trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c300f0f03cfc030f33bfcce3c00cf303
noncomputable def c450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c450trl c450trr
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c450t⟩
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tll.values = true := by
  decide +kernel
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tlr.values = true := by
  decide +kernel
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450trl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trl.values = true := by
  decide +kernel
theorem c450trr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trr.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c450trl c450trr (by decide +kernel) c450trl_closed c450trr_closed
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 10968789217
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fff430323c3f4003d03cf4fcfd000c7f3f0fffc3fc30000c3f030ffcc000f1
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c3f0f3fcccf0333f0cc300f0cf380c0e0f038000e003c80cf20c0383fce
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 14104789237
noncomputable def c452tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f0c3c033000c3030f0c3330
noncomputable def c452tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030ccc3300ccfc3ff00033c0c
noncomputable def c452tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c452tlll c452tllr
noncomputable def c452tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc73ccc333ccc0f33fcc
noncomputable def c452tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c452tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c452tlrl c452tlrr
noncomputable def c452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c452tll c452tlr
noncomputable def c452trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4f3dfcf433dc0f4c3df0f733d
noncomputable def c452trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcb0f23ff7ffd03c8cf2
noncomputable def c452trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c452trll c452trlr
noncomputable def c452trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef3380cef038f0efc3b0ce
noncomputable def c452trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3f3bfce30fcf3f
noncomputable def c452trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c452trrl c452trrr
noncomputable def c452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c452trl c452trr
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452tlll_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tlll.values = true := by
  decide +kernel
theorem c452tllr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tllr.values = true := by
  decide +kernel
theorem c452tll_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c452tlll c452tllr (by decide +kernel) c452tlll_closed c452tllr_closed
theorem c452tlrl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tlrl.values = true := by
  decide +kernel
theorem c452tlrr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tlrr.values = true := by
  decide +kernel
theorem c452tlr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c452tlrl c452tlrr (by decide +kernel) c452tlrl_closed c452tlrr_closed
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c452tll c452tlr (by decide +kernel) c452tll_closed c452tlr_closed
theorem c452trll_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trll.values = true := by
  decide +kernel
theorem c452trlr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trlr.values = true := by
  decide +kernel
theorem c452trl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c452trll c452trlr (by decide +kernel) c452trll_closed c452trlr_closed
theorem c452trrl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trrl.values = true := by
  decide +kernel
theorem c452trrr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trrr.values = true := by
  decide +kernel
theorem c452trr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c452trrl c452trrr (by decide +kernel) c452trrl_closed c452trrr_closed
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c452trl c452trr (by decide +kernel) c452trl_closed c452trr_closed
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 14104789337
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cf4f3dfcf40f1f333fcc0cc403d
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce3038f0e0338cf23ff7ffd03c8ff2
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f0f38fceff3bc3f
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 14104789357
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf333cf000c3c30fcc3ff0
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3cf7f3d33f7c3d03c403d30f433d
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce3c380ce3338ff2fff40f233c8c0e
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3f3bfce30fcf3f
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 14104789377
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdfcf4cfdf3f433d00f4c3df0f4f3d
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce3c3bf0e0338c0e03c8cf23fcbc0e
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f0f38fceff3bc3f
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 14104789397
noncomputable def c456tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf333cf000c3c30fcc3ff0
noncomputable def c456tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3d03c403d0cf7f3d
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c456tll c456tlr
noncomputable def c456trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380ce3338c0e03c8cf23fc8f0e
noncomputable def c456trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3f3bfce30fcf3f
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c456t⟩
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tll.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tlr.values = true := by
  decide +kernel
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456trl.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456trr.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 14104789437
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3d03c403d0cf7f3d
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380ce3338c0e03c8cf23fc8f0e
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3f3bfce30fcf3f
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 14104789537
noncomputable def c458tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c458tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d00f433d3cf40f13ff3ffc0cc43f1
noncomputable def c458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c458tll c458tlr
noncomputable def c458trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c0e3c380ce03c8cf2f3f4ffdfff4ff2
noncomputable def c458trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f0f38fceff3bc3f
noncomputable def c458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c458trl c458trr
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c458t⟩
theorem c458tll_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tll.values = true := by
  decide +kernel
theorem c458tlr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tlr.values = true := by
  decide +kernel
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c458tll c458tlr (by decide +kernel) c458tll_closed c458tlr_closed
theorem c458trl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458trl.values = true := by
  decide +kernel
theorem c458trr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458trr.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c458trl c458trr (by decide +kernel) c458trl_closed c458trr_closed
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 14104789557
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3d03c403d0cf7f3d
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380ce3338c0e03c8cf23fc8f0e
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3f3bfce30fcf3f
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 14104789577
noncomputable def c460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3d03c403d0cf7f3d
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c460tll c460tlr
noncomputable def c460trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380ce3338c0e03c8cf23fc8f0e
noncomputable def c460trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3f3bfce30fcf3f
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c460t⟩
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tll.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tlr.values = true := by
  decide +kernel
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460trl.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460trr.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 14104789597
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff4f3d03c403d0cf7f3d
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce333bcce0f38f0e33c8ff230380ce
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 15448789217
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e2da36fa4078b9cdbe901e34736fa4078a9b46dd01e34739b74078b68e6dd8dce0029b940788000ba9000146ea6763738003ca100000029a540000000180b9d0000060000000032810000e6ea674078b9ce6dd
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf46ea33c003800a8b7000ee6ea33c003b68dd46000ee737518003d1cdd468dce000100cf1bb68e7363c6ee739cd8f1bd1ce736b9f20001438000014d3820000dd4ce08002800050e3c6e0536878f1ba9b4736
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038174126978) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa374e6e94da368ea39ce739b46d1cd739a05340050000), (unpackWindows 5 3 5 0x1e3701e31b9c0038000), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038174126978) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 16088789217
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x78e68dbe901e2e736fa4078d1cdbe901e39a39b74078b9ce6dd01e34739b740788f346dd8dce000f29400039ba99d000146ea674000000328100000000602e74800018000000029a540788000ba9
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3d1ba8cf000e002a2dc003b9ba8cf000f9a37518003b9cdd46000f473751a37380004833c6f9a39cd8f1bb9ce7363c6f4739cd8002800050e00000534e0800037533823c6e01e6878f1b8f34736
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038174126978) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x51ba737401e479a668ea39ce73b346d1cd739a00280018000), (unpackWindows 5 3 5 0x1e3701e31b9c0038000), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038174126978) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 16728789217
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03dfc3c4003d3c0f400f1000c3c03000cc4f0f1
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f2003c830f23c3c8f0320ccf4f33dfccf7f032
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcce0c338f0cefc338300e0f3c8fcf2ff3cbf00e
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33ffc0fc333f3ccfc303f3f33bfccefc00cf03f
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 17368789217
noncomputable def c465tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xef9800abbd00010bc1a54ef98003aa59be6000ea9400042f028100000000601f3480001800000000ca04000000a695
noncomputable def c465tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9be6abc2ef4059aaf0bbd3be6abc2ef66f98eb0bbd000e3ac2ef40598eb0bbd3be63ac2ef4003aaf0bbd
noncomputable def c465tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678314806205) c465tlll c465tllr
noncomputable def c465tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e1781e000a0001439f37800050e0001585e078000014d38201670bc2ef4ef9c2f0bbd9be70bc2ef40005e0d382
noncomputable def c465tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1df585e709f3781579c2000b585e70807781579c27cde00026a8b3780759c27cde01d6708b3781579c2
noncomputable def c465tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078039466) c465tlrl c465tlrr
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009716157) c465tll c465tlr
noncomputable def c465trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77815784e01de01d6138b37807584e7cde01d6138b37de179c27cdf585e708002de179c201df785e709f37de179c2
noncomputable def c465trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cdf785e138002de1784e01df785e138b37d61784e7cde055e138002d61784e01df585e139f37d61784e
noncomputable def c465trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770813818958) c465trll c465trlr
noncomputable def c465trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9be60029f7e6f980037d73be60029f7c003aaf07b73be6000120e6f98000483000e0029edc003c2f07b7
noncomputable def c465trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9be70bc1f7c059c2f07df3be70bc1f7cef9aaf07df3be63ac1f7e6f98eb07df0166abc1f7e6f9aaf07df
noncomputable def c465trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24040376287) c465trrl c465trrr
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145300609102) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770902686146) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f0bd61702ae01d61782af01d6000280018000), (unpackWindows 9 3 5 0x4df33be602cdf37966f01de001c0028000), c465t⟩
theorem c465tlll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlll.values = true := by
  decide +kernel
theorem c465tllr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tllr.values = true := by
  decide +kernel
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678314806205) c465tlll c465tllr (by decide +kernel) c465tlll_closed c465tllr_closed
theorem c465tlrl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlrl.values = true := by
  decide +kernel
theorem c465tlrr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlrr.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078039466) c465tlrl c465tlrr (by decide +kernel) c465tlrl_closed c465tlrr_closed
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009716157) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trll.values = true := by
  decide +kernel
theorem c465trlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trlr.values = true := by
  decide +kernel
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770813818958) c465trll c465trlr (by decide +kernel) c465trll_closed c465trlr_closed
theorem c465trrl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trrl.values = true := by
  decide +kernel
theorem c465trrr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trrr.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24040376287) c465trrl c465trrr (by decide +kernel) c465trrl_closed c465trrr_closed
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145300609102) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770902686146) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 20504789357
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f3c38cf23038c3f0cf40f100f4ccc00c00cc0cc40f2
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 20504789437
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d00f433d3cf4331f3f0ffcfff00f1
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c0e3c380ce03c8cf2f3f4ffdfff4ff2
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3f0f38fceff3bc3f
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 20504789457
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d0cc40f100c00fc33f003d
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3f3c380ce03c8cf23038cce
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 23064789217
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f3338f0e0338c3f33c833d03c80f100c033100f4c0e
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 89589257
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e03c4030033003d
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 89589477
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e03c403003f003d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 729589437
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13fcf030fc0f3f3fff0000c3f030fcfc0f03c
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30c03833ce0ff3800f203cf4f0fd3fff40cf2
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 729589457
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383f303c8c0e3c3bc3d0cf40f100c0cfc00f7f3d
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 87197257
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3c00cc0230380c300f40f1c3c700c00c000c00c703d
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 87197357
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c403100c000cc033031
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330cc0ec0f4c02f00b003
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 87197457
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3c30ccc3c00fc0230380c300f40f1c3c703c00c003c30c703d
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 87837457
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0230380f100c003c30c403d
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 87197477
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f0033008c0e030f0f100f703c00c003c03c703d
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 88317577
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3c0cc7c3c00c003c30f033c
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0ce3338c0e0cf40f233c8f0e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 7894717217
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f40f133c4ff1ccc30f000c30300cc0031
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033cf0efc3bcce303bc0e3008f02003830e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 10454717217
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d0cf4ff133c43f100f70f000c733000c303003c00f1
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033ccce3c3bf0ef338c0ef038f023008302003830e
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 20694717217
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f433d3fc4cf10fc403d00c43f0cfc333000c3030c3c00f1
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0ff3f38ccef33bfce3c3bc0e0c3800e3008f02303bf0e
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 21974717217
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f433d0fc4ff100f403103c733000c3030c3c0cf1
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0fffc38ccef33bc0e0c3800e3008f023038f0e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 7896317217
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dffc003103c7f3000c3c300cc3cf0
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c38f0e030c00e3ff4c323cc8c0e
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 15576317217
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30ffcc320038c0e03c403d00c3c3000c4cfd
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 16856317217
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f100f433df3c3ff000c3c30fcc0031
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccce3f380c3303830e30c8f320038f0e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 20696317217
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d0cf403103c43f1f3c03f000c3c30fcc3ff0
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30ffcf0e3338fce0038c0e3ff4c323cc830e
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 21976317217
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d33f40f10fc403df3c3ff000c3c30fcc0031
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccce3f380c3303830e30c8f320038f0e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 2840317217
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0cc0e030c00f33f403d03f403100c3c3003c4c32
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 4121117217
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200f433d00c80f100c00f00fc03f1
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0c3003ccce0fc8c0e3c38fce
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 15640317217
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff00fcc0e030c3fff3f403d33f4c3100c3c3003c7c32
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 470717237
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4c03d003c4c0f130fc4c00c30c3300f0000c30030c33c00331
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc30f30f3cce0030c30c30c03b300e30cf430c20f30b30ce
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 470717277
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc400f10ccc733313ccc7033130cc7c00c000c0c00c00cc7c331
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3030fc0c30c03800c3c030f30c23c30b0002000f7003d0c30bf0c2
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 470717337
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc70cccf3300c00c0c303cc330c
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0e030cfc200f40fd3308c0e
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 470717397
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33308c0e300c0f100c300c0cc403d
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 470717437
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d33cf00331003c73ff0000c33030ccfc0c03c
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30030c0cc30cf0c3cc2303f4cffd0c308300e
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 470717497
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d000f4c03d00cf40331000c0c03c30cf000f1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3cc30c0cc30f30c00c30f308300ecc00c30c3
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 470717537
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330380c3330803d0ff4fc20cc70fccff0ff000c0cf0c0f00f1
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 470717577
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc230380f100c303c0cc403d
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 470717597
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc33308c0e3c380f100f733c00c303c0cc433d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 470877217
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc33308c0e3c3b03d0cf40f100c033100f733d
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 1751197217
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33d30fc4003d300f40331003c700f0000c30030c33c0c0f1
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f30c3c30c30330c3cc3cc33b3cce0f308300ecc03800c3
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 8151197217
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330803d03f433100c0c303cc00f1
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3c33038f0e030f00f
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 14551197217
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd003c4003d03cf73ff0000c33030ccfc00331
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f0cf0c3fc3300fc00c30c3083cc20c0380cc3
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 20951197217
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff030cfc230383c30ff40f100f4ff000c0cf00cc4cc2
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 472317337
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c03d33c8c0ef03033100c000c30300f1
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 472317377
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccf230380f100c3c0c0cc403d
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 472317537
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fc3ff3ffcfcf0cfc00c03f0f0f3cfc
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0e3338fce33c8ff20fc403d0cf4c0e
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 472317577
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33380c333c8c0e3c380f100f7f3c00c3c3c0cc433d
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 8152637217
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033cf0e303bc0efc3803d30f433100c033003c4cf2
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 20952637217
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8c3d0cf4f3d03c43f100c03f00cc403d
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfceff380c3fc38cce303bc0e3c3bcce
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 534877217
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30380c300f403003c4302
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 8216477217
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033cf0e303bc0efc3803d30f40f100c033033c4332
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 21016477217
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf403d30f433d33c43f100c03f003c4ff1
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfceff380c3fc38cce303bc0e3c3bcce
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 8216637217
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033cf0e303bc0efc38c3d0cc80f100c033000f4cf2
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 21016637217
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833d3cf43320fc403d00c03f003c4c3d
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfceff380c3fc38cce303bc0e3c3bcce
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 536797217
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3030ccc3f00c30e3c3bf033cc8c320cc80f100c003100f4c0e
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 727197257
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fd03c70f100f4cccf330c0c00c0c30f033031
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f33008c0ec0cccf3
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 727677257
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccc02303b0f300f40f1c3c7c0c00c0c0cc0c703d
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 727837257
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e003cf30023c008c00e0c0c400f1000c0300c300c4003d
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 729277257
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f40f1c3c403d3333ccc00c0c0cf033031
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf330c8c0e03cfcf3
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 726717277
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3c008c0ec3cf0f100f7c0c00c0c0c03c703d
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 727197277
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd00f40f1c3c703d30c4cccf330c0c00c0c30f033c31
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcf03303ccc0ef00b00e00cf0f3
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 727517277
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3c03b002f008c0e00f4c3103c4c0c00c0c3033300fd
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 727837277
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc020038c0e03c403d00c0c0c00c7002
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 729117277
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4f3103c403d3330fcc00c0cf03030c31
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c33b3ce03cf00ef0cbcf2ffc8c0e
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 729437277
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce03cccf23fc8c0e03c403d00c0c0c0cc7032
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 727197377
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0cc3c33cf0ccfc33330000c33030cf0c33f30
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf40031003c4f3cc0f030f0cc3f330ffcc
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0e0f008000e0c038cffd303f4ccfd30ff43002
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc00f30cfccc3330fc38c033330cccf33
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 727837477
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3f008c0e03c403030f003d
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 729437477
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33338fce303bcf2ffc8f0ef0c803d0cf4f3c00c0c3c03c7f32
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 16086557497
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc0f3303bc330ffc03d33f4c3c00c3c3003c7cfd
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 17366557497
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3f43f3d3c3f40c3d0f0f000f1000f4333d
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf38f0ce3f338330e3fff4300e0f0383f0e
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc0cff0cffcff333c0ccfc333cccc00f3
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 726717577
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc230380ce0cc40f100c303c30f003d
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 726877577
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d0cc40f100f4f3c00c0c3cf0f3f3c
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cccce03ccf0eccf4cc230380ce
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 728317577
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30338cce303833d33c8f0e03c7f3c0cc7c3c00c0c3c3cf003d
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 5912317217
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3038033f3f7c3d33f7c32c0f70f100f4c3100c3c3003c4c3d
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033fcf3c3cccf3003f0cf
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 12310557217
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0e0ccc0f300f4c3d00c00f133c4c0e
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 18712317217
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038cfdf3f7c3203c403d00c3c30f0c4c3d
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff03ccc3ff0fccff
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 3480317217
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30380f3f3f70fd33f4c32c0f70f100f703100c3c3003c40fd
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf303cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 11158717217
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3d00f43f13fc4c3d03c70f000c733000c303003c0cf1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0f033c0f3333bcce303fc0e3c3800e0c08f02303bf0e
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 11160317217
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff403d00c40f133f7cf03fc3f3000c3c3033c3ff0
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3cf0f0fccc0f333c30e3c3800e0cc8f3230380f3
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 14998557257
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd00f703d33f7ccc00c3c3033300f1
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f03cccf3f3cfc3f
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 16280317217
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fcc0e03cc3fff3f403d33f7c3100c3c3003c7c32
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 17560317217
noncomputable def c544tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c544tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff4fcfd3cff43f3d000f40c3d0ccf4f0fd
noncomputable def c544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c544tll c544tlr
noncomputable def c544trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c338330e0fc38300e3f0c8f3323fcc83c0e
noncomputable def c544trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc0cff0cffc303f3cf38ffce003cc3c3f
noncomputable def c544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c544trl c544trr
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c544t⟩
theorem c544tll_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tll.values = true := by
  decide +kernel
theorem c544tlr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tlr.values = true := by
  decide +kernel
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c544tll c544tlr (by decide +kernel) c544tll_closed c544tlr_closed
theorem c544trl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trl.values = true := by
  decide +kernel
theorem c544trr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trr.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c544trl c544trr (by decide +kernel) c544trl_closed c544trr_closed
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 1174717257
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f08c0e03c4030033003d
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 1174717477
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f08c0e03c403003f003d
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 1176317237
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cc33c33cf0c0c330c00c000c30030c0fc3c00c
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4cff1f3fc4c0f13f3300f31003c7c0f1
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c547tll c547tlr
noncomputable def c547trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03833f20c03bcf3df00f40f3d33cf403f2
noncomputable def c547trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3cc0cf30f3cc30f30cf3b33ce003ccf0f3
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xf0fc300), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trl.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trr.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 1176317257
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf4cf3d000f4c03df00f4fccc03cc4f0cc000c030cc0f33000f1
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf33f3cc30f33c3cc0cf300f3833ce00fc833f20c03800f3
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 1176317577
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7ffc0cc40f133f3cfc00c3c3cfcf0ffc
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333383ce3f38c0e33c83f23fc8f0e
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part172
