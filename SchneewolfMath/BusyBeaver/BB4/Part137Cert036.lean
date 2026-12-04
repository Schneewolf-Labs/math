import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2457M : Machine 4 := unpackMachine4 14702955217
noncomputable def c2457tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03f3c033f03cfc3ff30000c3f030ff0c0f0f0
noncomputable def c2457tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcd0cf340fcd0ff34f0cd3ffc3fff000304fccd
noncomputable def c2457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2457tll c2457tlr
noncomputable def c2457trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc030000ff0030300cfc3e0c3c83cf23c0f8ff3e
noncomputable def c2457trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f0ccfc0f3f0fcfcf03fffc0ff3c3fff0cfc3f
noncomputable def c2457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3843) c2457trl c2457trr
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2457t⟩
theorem c2457tll_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tll.values = true := by
  decide +kernel
theorem c2457tlr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tlr.values = true := by
  decide +kernel
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2457tll c2457tlr (by decide +kernel) c2457tll_closed c2457tlr_closed
theorem c2457trl_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457trl.values = true := by
  decide +kernel
theorem c2457trr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457trr.values = true := by
  decide +kernel
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3843) c2457trl c2457trr (by decide +kernel) c2457trl_closed c2457trr_closed
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 14702979217
noncomputable def c2458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0f8cf230fbc03f3f7c3d33f7c0100c3c300304332
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  decide +kernel
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 14702987217
noncomputable def c2459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccf2f0fbc0333f7cfd00c3c300304332
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2459t⟩
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  decide +kernel
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 14702995217
noncomputable def c2460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccf2f0fbc0333f7cfd00c3c300304332
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2460t⟩
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  decide +kernel
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 15982883217
noncomputable def c2461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3ef00cc3f0cc8cf200c3c010304c3e
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2461t⟩
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  decide +kernel
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 21102883237
noncomputable def c2462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13333ccc03040cc00c000cc0330cc
noncomputable def c2462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0fbc0330fccf2ccc8f32fccbcf2
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2462t⟩
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tl.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tr.values = true := by
  decide +kernel
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 21102883337
noncomputable def c2463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330f0cfc300cc3033c0c00c0330003030c
noncomputable def c2463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcc330ffc3ffcfbc030cc8cf2f0fbf03
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2463t⟩
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  decide +kernel
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 21102883377
noncomputable def c2464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ef0f833e33c83c10cc8ff2ff33ccc3f300cc00c00f033300c1
noncomputable def c2464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3f3f0ccc3f30fc03f3fbffefc0ffc3
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2464t⟩
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tl.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tr.values = true := by
  decide +kernel
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 21102883397
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbf3e33c83c10cc8ff2ff33ccc3f300cc00c00f033300c1
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3fff0ff03f30fc03fff80030c0cc3f
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 21102883477
noncomputable def c2466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef00c0c10cc8cfc00c00fcf3f0cf2
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2466t⟩
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  decide +kernel
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 21102883497
noncomputable def c2467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccf2f0fbc03f3f00c100c00fc33f0332
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2467t⟩
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  decide +kernel
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 21102883537
noncomputable def c2468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c133f3cfc00c03f003f03fc
noncomputable def c2468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3ff0ffcfff3fbffe33c8ff2f0fbc03
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2468t⟩
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tl.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tr.values = true := by
  decide +kernel
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 21102883577
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff2030433233c83fc3ff0cfc00c00fcf3f3ffc
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef00c3fe33fbcfe3ff8c3f
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 21102883597
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fbc3efcf8cf20f043323fcbffc0ff0ffc33f00300fc00fcf3f00c1
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffffcffc3f3cffcffff0fcc30f0c303000fc03fc0cc3f
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 750891237
noncomputable def c2471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3cbc3efccb3323cc8cf2f3370c1333700c00c3c300304332
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2471t⟩
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  decide +kernel
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 750891257
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8ccdf33403200040c100c3c30c0330c1
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 750891277
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccd00c80c100c3c30c0330c1
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 750891297
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd003300c00c0c30f0c00c1
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3cbc3e00cff320ccb3323cc8cf2
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 750891337
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cc3323337ccd33cb00c0307c3000c0c3000300cd
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 750891357
noncomputable def c2476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300f833233c8c3e3337c01030700c00c3c303007ccd
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2476t⟩
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476t.values = true := by
  decide +kernel
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 750891377
noncomputable def c2477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0c833233c8ccdf33700c00c3c300304c32
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2477t⟩
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  decide +kernel
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 750891397
noncomputable def c2478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc33233cbc3e0304ccd00c3c30c033ccd
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2478t⟩
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  decide +kernel
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 750891437
noncomputable def c2479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033403c00c0c30f0c303c
noncomputable def c2479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333cbcf2f0f8f32f334332cccbf32
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2479t⟩
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  decide +kernel
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 750891457
noncomputable def c2480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c304ccdf334c0100c3c30c0f00c1
noncomputable def c2480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c0fbc3e30cfcf23ccbf3233c803e
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2480t⟩
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tl.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tr.values = true := by
  decide +kernel
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 750891477
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340c100c3c30c0f30c1
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 750891497
noncomputable def c2482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3e30cccf23ccbf32f3c83323337ccd0304030f0c303cc307332
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2482t⟩
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  decide +kernel
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 750891557
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3307cc13337c3c00c3c30c0f00c1
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e33cbc3e0cfbf3e
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 750891577
noncomputable def c2484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cc33233cbcf20304ccd00c3c30c0f3ccd
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2484t⟩
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  decide +kernel
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 750899217
noncomputable def c2485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8ccdf33403203070c100c3c30000700d
noncomputable def c2485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2485t⟩
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tl.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tr.values = true := by
  decide +kernel
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 750907217
noncomputable def c2486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3e30cfcf2fcc8cf2c0fb332f334332c304030f0c00c13334f32
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2486t⟩
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  decide +kernel
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 2030915217
noncomputable def c2487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff0fbc3333c8f32fccbcf20cc8ccdf3340c100c3c30c307332
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2487t⟩
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  decide +kernel
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 3310915217
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbccd00cb03203070c100c3c300004ccd
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff3cbc3ef0cff320ccb3323cc8cf2
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 4590915217
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f33403230cb0c100c3c300304ccd
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fc3ef0cccf2ccc8f32fccbcf2
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 5870915217
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cfc33003fcf23ccbf3233cbc3e
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 8430915217
noncomputable def c2491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03fc3e0cc8cf2f0cc0cd3337c3000c0c300307ccd
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2491t⟩
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  decide +kernel
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 9710915217
noncomputable def c2492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f30cfc3330f8cf200fbc3ef3340c13334c0100c3c30f004332
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2492t⟩
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  decide +kernel
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 10990915217
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cf00f0cc8cf2f0fbccd30c80c100c3c303337c32
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 12270915217
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c03ccf2f0f8c333337ccd00c3c300304332
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 14830915217
noncomputable def c2495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340c100c0c30f0c30c1
noncomputable def c2495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff0fbc3300fccf2ccc8f32fccbcf2
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2495t⟩
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495tl.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495tr.values = true := by
  decide +kernel
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 16110915217
noncomputable def c2496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33323337ccd0cc80c100c3c3030070c1
noncomputable def c2496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff0f8c33f0cc03efcc8cf2f3cb03e
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2496t⟩
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tl.values = true := by
  decide +kernel
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tr.values = true := by
  decide +kernel
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 17390915217
noncomputable def c2497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd30cb0c100c3c300304ccd
noncomputable def c2497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3ef0cccf2ccc8f32fccbcf2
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
noncomputable def c2498M : Machine 4 := unpackMachine4 18670915217
noncomputable def c2498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc33f0cfcf2fcc8cf2f0fb332f334332c304030f0c00c13334f32
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2498t⟩
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  decide +kernel
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 23790915217
noncomputable def c2499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c0fccf2f3cbc3e3337ccd00c3c300304332
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2499t⟩
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  decide +kernel
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 750931237
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf0433c13cf0400c13c333f0ccf0304f30cf0030330c303c00030c00c3f030f03c3f30c
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfcc33f33cfcfff3e0fcf8ff3efc0cff03efc3c8f03efcccbf0cd00cc8f3320c3c80f3e
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 750931257
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcf2f0fbf320cc8f3233c8ccd03070c13c30030f0c030cfc33ccd
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 750931277
noncomputable def c2502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c1c304ccdcc30f0c00c3c300c33f0c
noncomputable def c2502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcf230fbc3e03cb0f2ccc8f32fcc8cf2
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2502t⟩
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tl.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tr.values = true := by
  decide +kernel
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 750931297
noncomputable def c2503tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf330fccc3c3300ccc3333000cc30330000c33030fc0c0c330
noncomputable def c2503tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33c30c0cc33330c00c33030ccc030f00cfc030c30c
noncomputable def c2503tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2503tlll c2503tllr
noncomputable def c2503tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc1303343cc1cf304fcc1c3304ccc10030700c103307ccc1
noncomputable def c2503tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3343ccdcf334fccdc3334cccd3c337f0cd03337cccd
noncomputable def c2503tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2503tlrl c2503tlrr
noncomputable def c2503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2503tll c2503tlr
noncomputable def c2503trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f2fc3cbf3320c3cb30f20cccb3332c0cc8c332f0cc8f332
noncomputable def c2503trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfb033e30cfbc33e3c0fbf03ecf3c8fcf2ff3c8033e
noncomputable def c2503trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2503trll c2503trlr
noncomputable def c2503trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cf00f3303cfc0f3f00cff0333ccfbf33e300cc00f3
noncomputable def c2503trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3c33ccccf33c3cff0f3033cfccf3
noncomputable def c2503trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c2503trrl c2503trrr
noncomputable def c2503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c2503trl c2503trr
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2503t⟩
theorem c2503tlll_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tlll.values = true := by
  decide +kernel
theorem c2503tllr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tllr.values = true := by
  decide +kernel
theorem c2503tll_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2503tlll c2503tllr (by decide +kernel) c2503tlll_closed c2503tllr_closed
theorem c2503tlrl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tlrl.values = true := by
  decide +kernel
theorem c2503tlrr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tlrr.values = true := by
  decide +kernel
theorem c2503tlr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2503tlrl c2503tlrr (by decide +kernel) c2503tlrl_closed c2503tlrr_closed
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2503tll c2503tlr (by decide +kernel) c2503tll_closed c2503tlr_closed
theorem c2503trll_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503trll.values = true := by
  decide +kernel
theorem c2503trlr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503trlr.values = true := by
  decide +kernel
theorem c2503trl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2503trll c2503trlr (by decide +kernel) c2503trll_closed c2503trlr_closed
theorem c2503trrl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503trrl.values = true := by
  decide +kernel
theorem c2503trrr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503trrr.values = true := by
  decide +kernel
theorem c2503trr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c2503trrl c2503trrr (by decide +kernel) c2503trrl_closed c2503trrr_closed
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c2503trl c2503trr (by decide +kernel) c2503trl_closed c2503trr_closed
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 750931337
noncomputable def c2504tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030f00cfcfc3fff000033ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2504tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc333fccc0fc30ff0cffc30330c3cc30fc0c030303c0cff033f30c
noncomputable def c2504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c2504tll c2504tlr
noncomputable def c2504trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc830f2fcf34ffcdfff34fccdff334f0cdfff3000c1fc334f3cd
noncomputable def c2504trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcffff3ffccff0f3ff3cff033ff0ccf33e3c0f8fc3e3fcfbf333
noncomputable def c2504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2504trl c2504trr
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2504t⟩
theorem c2504tll_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tll.values = true := by
  decide +kernel
theorem c2504tlr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tlr.values = true := by
  decide +kernel
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c2504tll c2504tlr (by decide +kernel) c2504tll_closed c2504tlr_closed
theorem c2504trl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504trl.values = true := by
  decide +kernel
theorem c2504trr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504trr.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2504trl c2504trr (by decide +kernel) c2504trl_closed c2504trr_closed
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 750931357
noncomputable def c2505tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77e2d49347b638b524d1ed8d2549348b6201e2cb0077d2549348b6349524d000062d491c01de01e2cb22b4800018000000000601eb4800018000014952471ed88078b2c
noncomputable def c2505tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bdb6a4a915b16da92a45000e3c5a8f4ef6ca92a456c5b2a4a915b158003c25000f2a4a8f40005a922010000000c8040004a922013bd6000f094003da92a3d
noncomputable def c2505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394682116404) c2505tll c2505tlr
noncomputable def c2505trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8b634951b28077e2d46ca000f6a49e48077d2546ca7b634951b2a2d8800058e000e000de4800052443826c5a3c5a914000006438201de0001638003ca92792
noncomputable def c2505trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bd6000120db1580004837b6201e1b6a2d880786da6c5a000e389b16da928d23bda3c5a349b16ca928d28b638b51b28ef6ca928d23bdb6a4a349b168f168d2
noncomputable def c2505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119804208842) c2505trl c2505trr
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028257835589) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf03c5b16a5254b5252a480018000), (unpackWindows 9 3 5 0x45b17b6203bdb169ded6c5677ac0038000), c2505t⟩
theorem c2505tll_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tll.values = true := by
  decide +kernel
theorem c2505tlr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tlr.values = true := by
  decide +kernel
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394682116404) c2505tll c2505tlr (by decide +kernel) c2505tll_closed c2505tlr_closed
theorem c2505trl_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505trl.values = true := by
  decide +kernel
theorem c2505trr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505trr.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119804208842) c2505trl c2505trr (by decide +kernel) c2505trl_closed c2505trr_closed
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028257835589) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 750931437
noncomputable def c2506tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f00ffc3fcf00cfc0f3f03c3c3f0f0000c3f03003cc0fcf0
noncomputable def c2506tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f03f3c3fcf3ff3c3ccf3f33cfffc3f03c0ccf00f3c
noncomputable def c2506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2506tll c2506tlr
noncomputable def c2506trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3433cd3cf37f3cd03304f0cdfcff3fffc00307f0cd
noncomputable def c2506trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffccff3efc0cff3f30c3c83cf23ff37ffcd00cc8f03e
noncomputable def c2506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2506trl c2506trr
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261372) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c2506t⟩
theorem c2506tll_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tll.values = true := by
  decide +kernel
theorem c2506tlr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tlr.values = true := by
  decide +kernel
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2506tll c2506tlr (by decide +kernel) c2506tll_closed c2506tlr_closed
theorem c2506trl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506trl.values = true := by
  decide +kernel
theorem c2506trr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506trr.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2506trl c2506trr (by decide +kernel) c2506trl_closed c2506trr_closed
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261372) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 750931457
noncomputable def c2507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc13337c010304cc10cf0f3c00c3c30f0f3f3c
noncomputable def c2507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3ef0cccf3f0f833e0cc8cf230f8f3e
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2507t⟩
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tl.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tr.values = true := by
  decide +kernel
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 750931477
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cccf2f334332f3cbf3c030433c00c3c303cf0ccd
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 750931497
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf333cbccd0ccbc3e0304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 750931557
noncomputable def c2510tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c337f0cdfccf000c103304033c0ccf00330000c3f030fc0f0f33c
noncomputable def c2510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f3ff3ccf03e3ccfbf03300cc830f20f334fccdff3343cf2
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2510t⟩
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510tl.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510tr.values = true := by
  decide +kernel
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 750939217
noncomputable def c2511tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7bde01d24b4003c21083501da01d24b4ed58003a257bd6000e895af7807492d00010842074000421020100012840805eb4800018000000000601ab480001800000000c804000525081d
noncomputable def c2511tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7bdf49420f4ed78e9283d3b5f49420f5ef7ca1083d01db49420f5af7d25083d3b5f28420f5ef7c21083d01db28420f4ed7c21083d000e3a4a0d4076c21083d6bdf08420f5af7ca1083d
noncomputable def c2511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1017186357) c2511tll c2511tlr
noncomputable def c2511trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1db2841f08ed7ca107c26bdf0841f08076c2107c23b5f0841f09ef7c2107c2000f0841a49ef7800058e000e000da4800042043827bde3a4a0f4000006438201da0001638003ca10692
noncomputable def c2511trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed580004837bd6000120def780747ca7bde3a49f09af780747ca7bde000df49ef7d2507c23b5e3a49f08ed7d2507c27bdf2841f08076d2507c26bdf4941f09af78e927c2
noncomputable def c2511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853221832642) c2511trl c2511trr
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853159450685) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d07495250942108400018000), (unpackWindows 8 3 5 0x7bded7bced780ed7bd676ac0038000), c2511t⟩
theorem c2511tll_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tll.values = true := by
  decide +kernel
theorem c2511tlr_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tlr.values = true := by
  decide +kernel
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1017186357) c2511tll c2511tlr (by decide +kernel) c2511tll_closed c2511tlr_closed
theorem c2511trl_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511trl.values = true := by
  decide +kernel
theorem c2511trr_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511trr.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853221832642) c2511trl c2511trr (by decide +kernel) c2511trl_closed c2511trr_closed
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853159450685) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 750947237
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3307cc13337c0c00c3030f0c00c1
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e33cbc3e0cfbf3e
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 750947257
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30cb00100c3c30f0300c1
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e33cbc3e0cfbf3e
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 750947277
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0cb0c13337c0c00c3c300307ccd
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf3efcfbc33f0f833efcc8cf2f3cb33e
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 750947297
noncomputable def c2515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c334ccdf3340c1c307c3000c0c30f0300cd
noncomputable def c2515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcfb033f0cc33eccfbcf2fcc8cf2f0f8f3e
noncomputable def c2515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2515tl c2515tr
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2515t⟩
theorem c2515tl_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tl.values = true := by
  decide +kernel
theorem c2515tr_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tr.values = true := by
  decide +kernel
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2515tl c2515tr (by decide +kernel) c2515tl_closed c2515tr_closed
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 750947337
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340c13334c0c00c3c300033c0c
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e33cbc3e0cfbf3e
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 750947357
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ccdf3343320304c0d00c3c30f033c0d
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 750947377
noncomputable def c2518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccf3ef0f833efcf8cf2f3343320304030f0c3c0c3334c3e
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2518t⟩
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  decide +kernel
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 750947437
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3e0cc8ccdf337c3c00c3c300304cf2
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 750947457
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ccdf337c0100c3c30f0f00c1
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 750947477
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccf3ef0f833efcf8332f337c320304030f0c3c3c3334cf2
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 750947497
noncomputable def c2522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3e0cc8ccdf337c3c00c3c300304cf2
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2522t⟩
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  decide +kernel
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 750947557
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3e0cc8ccdf337c3c00c3c300304cf2
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 3310955217
noncomputable def c2524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3fc3e33cbcf2f0ccf32f334332c304030f0c00c13337f32
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2524t⟩
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  decide +kernel
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 4590955217
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f30fbc3ec3c8cf2f3cbc33
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 9710955217
noncomputable def c2526tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xedcca1283dcbf3284a0f4003d212835cbd6000ec94003ca12835000e3b520d40004a1220100014848805eb4800018000000000601ab480001800000000c804ed58003b25
noncomputable def c2526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b732849f0b2fcca127c2000e000da48003ca12692000f4849a48000424438201da000163b2fc8ed483dcbf3484a0f4edc8ed483d00000190e09f97800058e
noncomputable def c2526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021348751421) c2526tll c2526tlr
noncomputable def c2526trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7e5e01db34b2fc80037da6e5f6a43329f97da90cca6e5e01db349b97c250cca7e5f094332b2fc8ed47c2cbf34849f08edc8ed47c201db0943328076da90cca
noncomputable def c2526trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6e5f6a4259df97da909676e5f094259df97c25096701db6a4259db978076a2f7e5e01da8bc0005a9091fcbd6000120c000425091f01da01da8bc076c250967
noncomputable def c2526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383645315) c2526trl c2526trr
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021348751298) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec3b529094a12b52109400018000), (unpackWindows 9 3 5 0x65f93b72fcbdb9780edcbd676ac0038000), c2526t⟩
theorem c2526tll_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tll.values = true := by
  decide +kernel
theorem c2526tlr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tlr.values = true := by
  decide +kernel
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021348751421) c2526tll c2526tlr (by decide +kernel) c2526tll_closed c2526tlr_closed
theorem c2526trl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trl.values = true := by
  decide +kernel
theorem c2526trr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trr.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383645315) c2526trl c2526trr (by decide +kernel) c2526trl_closed c2526trr_closed
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021348751298) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 12270955217
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x177be89400042efa250000000c804ed58003a250000f7be894004ddef7d000130bbdf40004d250bc000000000601ab480001800012f7bdf40004ca177d0
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76807492f000e3a4a0dc0005df448300010bd120c000525081f3b56000120c0004a1048300000190e08076800058e000e000da480003df4483
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77691429) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a1700e83a4a92842efbbdef7bc0018000), (unpackWindows 4 3 5 0x1da76ac0038000), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77691429) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 14830955217
noncomputable def c2528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3433cd3cf34f0cdfffc000c1fc3343ff03cfc3f3f0fc3c00030fc0c0f0f00cfc0fff0
noncomputable def c2528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3f0fcfcff3ffccfc333f3ccfc0f3ffc0cc30f23c0fbffcd0ff34ffcd00cc80f33
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2528t⟩
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tl.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tr.values = true := by
  decide +kernel
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 17390955217
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc33f3cbc3e0cffccd0cc80c100c3c303334cf2
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 23790955217
noncomputable def c2530t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfc333f3ccfffcfe0f3f8fcfefc0ccf03e00cc830f23c3340030fc0c000c1fc3340cfe
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2530t⟩
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530t.values = true := by
  decide +kernel
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 750971237
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3307cc133f7c0c00c3030f0c00c1
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e33cbc3e0cfbf3e
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 750971257
noncomputable def c2532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cc33230cbc3233c80c133f7c0c00c3c30c007cfd
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2532t⟩
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  decide +kernel
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 750971277
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f7cfdc0c80c100c3c30f0330c1
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 750971297
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fd3033c0c00c0c30f0c00c1
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3cbc3ec0cff320ccb3323cc8cf2
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 750971337
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f3f433233cbc0c030400c00c3c303030cfd
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 750971357
noncomputable def c2536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f3f433233c8c3df0f7c0c00c3c300304cfd
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2536t⟩
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  decide +kernel
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 750971377
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cc33233c8c3e0304cfd00c3c30f033cfd
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 750971437
noncomputable def c2538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0304cfd00c3c30f0f3cfd
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2538t⟩
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  decide +kernel
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 750971457
noncomputable def c2539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc330cc8cf230f80c133f7c3c00c3c30f007cfd
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2539t⟩
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  decide +kernel
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 750971477
noncomputable def c2540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfc320cc8cf20304cfd00c3c30f0f3cfd
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2540t⟩
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  decide +kernel
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 750971497
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0304cfd00c3c30f0f3cfd
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 750971557
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0304cfd00c3c30f0f3cfd
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 750979217
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc330cc8cf230fbc3d33f7c0100c3c300307cfd
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 750987217
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc8cf2f0f8cfd00c3c300307cfd
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 3310995217
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03ccf2f0c8332f0f8cfdf3f700100c3c300304c32
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 4590995217
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f703230cb0c100c3c300304cfd
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3ef0cccf2ccc8f32fccbcf2
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 5870995217
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0fd33f7cfd03070c100c0c30f0c00fd
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cfc33303fcf23ccbf3233cbc3e
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 9710995217
noncomputable def c2548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2548t⟩
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  decide +kernel
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 10990995217
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03ccf230fbc3e33f7cfd00c3c300304332
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 12270995217
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cccf2f0fbc33f3f40fd33f7c3000c0c300304332
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 14830995217
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f0fbc3333f7cfd00c3c300304332
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 16110995217
noncomputable def c2552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f33c8c3ef0f8cfdf3f7c0100c3c300304332
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2552t⟩
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  decide +kernel
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 17390995217
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fc33233cbc3e33f7cfd00c3c300307c32
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 18670995217
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f0fbc3333f7cfd00c3c300304332
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 22510995217
noncomputable def c2555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f0fbc3333f7cfd00c3c300304332
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2555t⟩
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  decide +kernel
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 23790995217
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3ff0f8cfef3fbcfd0cc80c100c3c3033f4cf2
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 751011237
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073cc3f33fcc03330cc00c3c3000303cc
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccf2f3cbc3eccc8f3233f7cfd0ccbf32
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 751011337
noncomputable def c2558tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c033f00c00033f3f0fffc0300cfc3c3f330ffcc00c30000c3f030ff0c3fcf0
noncomputable def c2558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc3cf33f0cc3fc33ff0cff333f30c03c33fc0c0f030fc0c3cc303f0c
noncomputable def c2558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c2558tll c2558tlr
noncomputable def c2558trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffd00ccbf3fdff3f4f3fd3fff4f0fdfc3f7ffcc0ff30ffcc00304fcfd
noncomputable def c2558trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f3fffcff0f3fcccfff33ff3ccff3efc0ccfc3e0f3c8f03e3ccfbfc33
noncomputable def c2558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2558trl c2558trr
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2558t⟩
theorem c2558tll_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tll.values = true := by
  decide +kernel
theorem c2558tlr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tlr.values = true := by
  decide +kernel
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c2558tll c2558tlr (by decide +kernel) c2558tll_closed c2558tlr_closed
theorem c2558trl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trl.values = true := by
  decide +kernel
theorem c2558trr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trr.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2558trl c2558trr (by decide +kernel) c2558trl_closed c2558trr_closed
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 751011377
noncomputable def c2559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c8f03efc3f400c13c3f403323cf33f0cc0cf33f00c000c3f0303c333f3cc
noncomputable def c2559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcff0f3fc0ccf0f30cfcc3f3e3fcfbf33e0ccf8f33e03cfbff3e
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2559t⟩
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559tl.values = true := by
  decide +kernel
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559tr.values = true := by
  decide +kernel
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 751011437
noncomputable def c2560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333cbc3ef3f40c133f43323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2560t⟩
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  decide +kernel
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 751011457
noncomputable def c2561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f3f433233cbffc03043fc00c3c303ff0cfd
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2561t⟩
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  decide +kernel
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 9711019217
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38ef59b501db0ac2af4ed58003ba501da01deab4003d6159b5000159cc80400042b399d00000000601ab480001800000000c8040005eb399d
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b5e3bd613c076deb37ce3b56000120ced7d61584f000e000da48003d67369200000190e080004e6438201da0001638076c2b37ce
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31908891325) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b8ef5ac2b7ace159d673bd610ac00018000), (unpackWindows 4 3 5 0x1da76ac0038000), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31908891325) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 12271019217
noncomputable def c2563tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1de000163800056a43820001fe90e080038fb9abd0001ab7fa94077807dcad00000190e080007735a9d00019ad48040005bfd20100132d5bf6000000001807ad20000600004b356fd80000000c804ef58003ea5
noncomputable def c2563tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xef8cb5667f3be23ee655cef8b35667f01dfab3351c003d99ab3f000f996acfc077f732d470000cd5ac7cef580004830001ab5920c077f7358d6000f9ad5e48003dbfd79201dfab7e3d80004b56b1f
noncomputable def c2563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538322) c2563tl c2563tr
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x356fdbfd00fb996accd0fb996accd5bb9ae6b5ee65ab300018000), (unpackWindows 4 3 5 0x1de77ac0038000), c2563t⟩
theorem c2563tl_closed : every (GhostNGram.checkLocal c2563M c2563S 2) c2563tl.values = true := by
  decide +kernel
theorem c2563tr_closed : every (GhostNGram.checkLocal c2563M c2563S 2) c2563tr.values = true := by
  decide +kernel
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 2) c2563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538322) c2563tl c2563tr (by decide +kernel) c2563tl_closed c2563tr_closed
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 16111019217
noncomputable def c2564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd03043c100c3c30f007c3d
noncomputable def c2564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff0fbcfe33c8ff230fbffe
noncomputable def c2564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2564tl c2564tr
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2564t⟩
theorem c2564tl_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tl.values = true := by
  decide +kernel
theorem c2564tr_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tr.values = true := by
  decide +kernel
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2564tl c2564tr (by decide +kernel) c2564tl_closed c2564tr_closed
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 17391019217
noncomputable def c2565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0f04cfd00c3c300307cfd
noncomputable def c2565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfe33c8ff2f0fbffe
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2565t⟩
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tl.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tr.values = true := by
  decide +kernel
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 18671019217
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff43c100c3c300304cfd
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfe33c8ff2f0fbffe
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 22511019217
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff43c100c3c300304cfd
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfe33c8ff2f0fbffe
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 23791019217
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc83fd3ff7ffd0f04cfd00c3c300307cfd
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff3f8ffe3fcbc3e33fbffe
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 3311027217
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cffef0f83fefff8cf2f3f4332c0f4030f0c00c133f7cf2
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 4591027217
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c304cfd00c3c300307cfd
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f0ccccfcff8ffec0fbc3e0ffbffe
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 5871027217
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3c8f320ccb332fcc8cfd03f70fd030403030c3c30c307cfd
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333fc3300cf033c03cffe0ffb3fe33f8ff2ffcbc3ef3fbffe
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 9711027217
noncomputable def c2572tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3bfa3dc3700efec210dc03bfbb843700efe8070dc000000000601ab480001803bfa000f700efe8e10dc0
noncomputable def c2572tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3bfbbdef700efe8f7bdc03bfb0def700efec21bdc03bfbbdc3700efe807bdc03bfa386f700efeee1bdc0
noncomputable def c2572tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030460214720) c2572tlll c2572tllr
noncomputable def c2572tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfbdc2b740038f70add000f0dc2b740006e10acd3b56000f2940038e10acd00010842b340768070add
noncomputable def c2572tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10854e08077ef7bcf500000190e080778f7bcf501de386f3d4077c21bcf501dfb86f3d4077c37bcf5
noncomputable def c2572tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078544117) c2572tlrl c2572tlrr
noncomputable def c2572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2572tll c2572tlr
noncomputable def c2572trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfbde6ef80038f79bbe000f0de6ef80768079bae000e000da48000421599e0001b8566780038e159b6
noncomputable def c2572trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1de3dc3b0c077c210ec301dfb843b0c0778070ec3000f0841f58003ee107d63b56000120c0778e10ec3
noncomputable def c2572trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954271702) c2572trll c2572trlr
noncomputable def c2572trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1efbdee19c07b8f7b86701ef0dee19c07bc21b86701ee01ee19c07b8e1b86701efb86e19c009ef7085700263dc215c009c3708570027084215c077ef70ec301e601c215c0098e108570027b84215cedb8003867
noncomputable def c2572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32148754115) c2572trl c2572trr
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809602958) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xdef70dec7bdee1b8436386c03def7086e03dc370842101c2001c00018000), (unpackWindows 5 3 5 0xef01da76ac0038000), c2572t⟩
theorem c2572tlll_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tlll.values = true := by
  decide +kernel
theorem c2572tllr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tllr.values = true := by
  decide +kernel
theorem c2572tll_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030460214720) c2572tlll c2572tllr (by decide +kernel) c2572tlll_closed c2572tllr_closed
theorem c2572tlrl_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tlrl.values = true := by
  decide +kernel
theorem c2572tlrr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tlrr.values = true := by
  decide +kernel
theorem c2572tlr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078544117) c2572tlrl c2572tlrr (by decide +kernel) c2572tlrl_closed c2572tlrr_closed
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2572tll c2572tlr (by decide +kernel) c2572tll_closed c2572tlr_closed
theorem c2572trll_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572trll.values = true := by
  decide +kernel
theorem c2572trlr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572trlr.values = true := by
  decide +kernel
theorem c2572trl_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954271702) c2572trll c2572trlr (by decide +kernel) c2572trll_closed c2572trlr_closed
theorem c2572trr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572trr.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32148754115) c2572trl c2572trr (by decide +kernel) c2572trl_closed c2572trr_closed
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809602958) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 12271027217
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x77807bbae01de0001638003800379200014eece08000331dda500000190e0800063bb3823bd6000f694004e198ed00000000c804004cb14ed000000000601eb4800018000134663b40000629dda5
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x78e19867701e32c519dc078d19867701de01cb17c003e28cc47000ecc3311cefb800396f0001866287c0004b14a1f0001466287c0006294483000ecc763b8ef580004830000cc5120c0038e58a3f
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042929902) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xcc7714e8e58c331466258a007266198a300018000), (unpackWindows 4 3 5 0x1de77ac0038000), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 2) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 2) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 2) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042929902) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 16111027217
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfd0cc8cf20307c3d00c3c30f004cfd
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcffe33fbcfe0ffbffe
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 17391027217
noncomputable def c2575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc3333cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2575t⟩
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  decide +kernel
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 18671027217
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ffbc3333cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
