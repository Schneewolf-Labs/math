import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2455M : Machine 4 := unpackMachine4 14464215497
noncomputable def c2455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33343c2330c0fc00c3c300cf00f1
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2455t⟩
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  decide +kernel
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 14528215497
noncomputable def c2456tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c2456tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430dfff00f103f3cfc0ff000d
noncomputable def c2456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2456tll c2456tlr
noncomputable def c2456trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330fc033c0ff03ff343c23337ccd3f34c03
noncomputable def c2456trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3f0ffc330fff3f
noncomputable def c2456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2456trl c2456trr
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2456t⟩
theorem c2456tll_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tll.values = true := by
  decide +kernel
theorem c2456tlr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tlr.values = true := by
  decide +kernel
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2456tll c2456tlr (by decide +kernel) c2456tll_closed c2456tlr_closed
theorem c2456trl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456trl.values = true := by
  decide +kernel
theorem c2456trr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456trr.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2456trl c2456trr (by decide +kernel) c2456trl_closed c2456trr_closed
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 14656215497
noncomputable def c2457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c2457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdfff00f13337cfc3cf3f3c03f03fc
noncomputable def c2457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2457tll c2457tlr
noncomputable def c2457trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0fc033f37fcd0f0bf03
noncomputable def c2457trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2457trl c2457trr
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2457t⟩
theorem c2457tll_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tll.values = true := by
  decide +kernel
theorem c2457tlr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tlr.values = true := by
  decide +kernel
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2457tll c2457tlr (by decide +kernel) c2457tll_closed c2457tlr_closed
theorem c2457trl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457trl.values = true := by
  decide +kernel
theorem c2457trr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457trr.values = true := by
  decide +kernel
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2457trl c2457trr (by decide +kernel) c2457trl_closed c2457trr_closed
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 14784215497
noncomputable def c2458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f33cfcf30f08ccdf337c3303f0f3cfcf3c3c00c3c300cf00f1
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  decide +kernel
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 14976215497
noncomputable def c2459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33cfccd0f0bcf303c7f3c03f033c00c3c303cf0ccd
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2459t⟩
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  decide +kernel
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 15104215497
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00c3c30f0f3f3c
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf330ffc3f0f0bc3303c4ccdf334cf3
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 15168215497
noncomputable def c2461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3ff0f0f3f3000c3c300cc3cf0
noncomputable def c2461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f133343fcfcf00fcf3f3ffc
noncomputable def c2461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2461tll c2461tlr
noncomputable def c2461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf3f3cfc333f37fcd0f0bf33
noncomputable def c2461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2461trl c2461trr
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2461t⟩
theorem c2461tll_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tll.values = true := by
  decide +kernel
theorem c2461tlr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tlr.values = true := by
  decide +kernel
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2461tll c2461tlr (by decide +kernel) c2461tll_closed c2461tlr_closed
theorem c2461trl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461trl.values = true := by
  decide +kernel
theorem c2461trr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461trr.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2461trl c2461trr (by decide +kernel) c2461trl_closed c2461trr_closed
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 15296215497
noncomputable def c2462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103f0cfcf3f0f3c00c3c300cf3f3c
noncomputable def c2462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fc3ff3fffcf3f3343c233ccc3f
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2462t⟩
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tl.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tr.values = true := by
  decide +kernel
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 14464223497
noncomputable def c2463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c2463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430d00c40f1f3f03fcfff000d
noncomputable def c2463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2463tll c2463tlr
noncomputable def c2463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03330cc03f00cf03ff340c23337ccd3f343c2
noncomputable def c2463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3f0ffc330fff3f
noncomputable def c2463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2463trl c2463trr
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2463t⟩
theorem c2463tll_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tll.values = true := by
  decide +kernel
theorem c2463tlr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tlr.values = true := by
  decide +kernel
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2463tll c2463tlr (by decide +kernel) c2463tll_closed c2463tlr_closed
theorem c2463trl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trl.values = true := by
  decide +kernel
theorem c2463trr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trr.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2463trl c2463trr (by decide +kernel) c2463trl_closed c2463trr_closed
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 14528223497
noncomputable def c2464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d0ff3ffc00c4c0d
noncomputable def c2464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2464tll c2464tlr
noncomputable def c2464trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330fc033c0ff0303083c2f334fcdff34c03
noncomputable def c2464trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3f0ffc330fff3f
noncomputable def c2464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2464trl c2464trr
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2464t⟩
theorem c2464tll_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tll.values = true := by
  decide +kernel
theorem c2464tlr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tlr.values = true := by
  decide +kernel
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2464tll c2464tlr (by decide +kernel) c2464tll_closed c2464tlr_closed
theorem c2464trl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464trl.values = true := by
  decide +kernel
theorem c2464trr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464trr.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2464trl c2464trr (by decide +kernel) c2464trl_closed c2464trr_closed
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 14656223497
noncomputable def c2465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cfcf003c3fc3ff0f0f3f3033c3c3000c0c303cc3cf0
noncomputable def c2465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d3037c0d0c3433103c7ffcf3f03fc00c400d
noncomputable def c2465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2465tll c2465tlr
noncomputable def c2465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ccc3300fc033c0ffcd03083cd3337ccd3f343c2
noncomputable def c2465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfc03f3f0ffc330fcf3f
noncomputable def c2465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2465trl c2465trr
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2465t⟩
theorem c2465tll_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tll.values = true := by
  decide +kernel
theorem c2465tlr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tlr.values = true := by
  decide +kernel
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2465tll c2465tlr (by decide +kernel) c2465tll_closed c2465tlr_closed
theorem c2465trl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465trl.values = true := by
  decide +kernel
theorem c2465trr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465trr.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2465trl c2465trr (by decide +kernel) c2465trl_closed c2465trr_closed
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 14784223497
noncomputable def c2466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d0ff3ffc00c4c0d
noncomputable def c2466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2466tll c2466tlr
noncomputable def c2466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff3303083c2f334fcdff34c33
noncomputable def c2466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2466trl c2466trr
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2466t⟩
theorem c2466tll_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tll.values = true := by
  decide +kernel
theorem c2466tlr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tlr.values = true := by
  decide +kernel
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2466tll c2466tlr (by decide +kernel) c2466tll_closed c2466tlr_closed
theorem c2466trl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466trl.values = true := by
  decide +kernel
theorem c2466trr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466trr.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2466trl c2466trr (by decide +kernel) c2466trl_closed c2466trr_closed
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 14976223497
noncomputable def c2467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d0ff3ffc00c4c0d
noncomputable def c2467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2467tll c2467tlr
noncomputable def c2467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff3303083c2f334fcdff34c33
noncomputable def c2467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2467trl c2467trr
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2467t⟩
theorem c2467tll_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tll.values = true := by
  decide +kernel
theorem c2467tlr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tlr.values = true := by
  decide +kernel
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2467tll c2467tlr (by decide +kernel) c2467tll_closed c2467tlr_closed
theorem c2467trl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467trl.values = true := by
  decide +kernel
theorem c2467trr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467trr.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2467trl c2467trr (by decide +kernel) c2467trl_closed c2467trr_closed
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 15104223497
noncomputable def c2468tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2468tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430d00c40f10ff0ffcfff000d
noncomputable def c2468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2468tll c2468tlr
noncomputable def c2468trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33ff340c23337ccd3f343c2
noncomputable def c2468trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2468trl c2468trr
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2468t⟩
theorem c2468tll_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tll.values = true := by
  decide +kernel
theorem c2468tlr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tlr.values = true := by
  decide +kernel
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2468tll c2468tlr (by decide +kernel) c2468tll_closed c2468tlr_closed
theorem c2468trl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468trl.values = true := by
  decide +kernel
theorem c2468trr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468trr.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2468trl c2468trr (by decide +kernel) c2468trl_closed c2468trr_closed
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 15168223497
noncomputable def c2469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcf3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d0337c0d0c34f0d03c400dfff00310cc4c0d
noncomputable def c2469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2469tll c2469tlr
noncomputable def c2469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33ff340c2f3343cd3f343c2
noncomputable def c2469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2469trl c2469trr
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2469t⟩
theorem c2469tll_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tll.values = true := by
  decide +kernel
theorem c2469tlr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tlr.values = true := by
  decide +kernel
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2469tll c2469tlr (by decide +kernel) c2469tll_closed c2469tlr_closed
theorem c2469trl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469trl.values = true := by
  decide +kernel
theorem c2469trr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469trr.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2469trl c2469trr (by decide +kernel) c2469trl_closed c2469trr_closed
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 15296223497
noncomputable def c2470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf00fcf0f033c3cf3ff000f3f3000c3c30f3c0c3c
noncomputable def c2470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c3400d3037c0dfff0031f3f03fc3ff00f1
noncomputable def c2470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2470tll c2470tlr
noncomputable def c2470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0ccf33fccc0c20f08fcd3337ccdff34c33
noncomputable def c2470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3fffccc3ff0fc0ff
noncomputable def c2470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2470trl c2470trr
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2470t⟩
theorem c2470tll_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tll.values = true := by
  decide +kernel
theorem c2470tlr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tlr.values = true := by
  decide +kernel
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2470tll c2470tlr (by decide +kernel) c2470tll_closed c2470tlr_closed
theorem c2470trl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470trl.values = true := by
  decide +kernel
theorem c2470trr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470trr.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2470trl c2470trr (by decide +kernel) c2470trl_closed c2470trr_closed
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 14086631497
noncomputable def c2471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c20c380f100c3c3003f0ccd
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2471t⟩
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  decide +kernel
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 14099431497
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f00cfc3f3c0f3f03ffc0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc0f0e0c0fc3c3f0ff3403c20c3343ccd0cf34030e
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 14105831497
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfc003c4f3f03ffc000fc03cc0f0f0000c0f03000cc0fcf0
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc0f0e0c0fc333f0300803c20c33433cd0ff34030e
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 14115431497
noncomputable def c2474tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x969003ad727a400eb5c9616ed6d4258435db509e10d76d42785bb5b500065db953064400d738a5f0035ce2b240003000000000c00b240003000060032c5001ad6e54c
noncomputable def c2474tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x5db4cc4002d6d33118b00338967a6d6e7b400000314069ac00ce259e95db9ed0031bb5b709695db9ed068ed6ed601a35dbb58297ed6ed6000c0d76dc25a6d6e7b4
noncomputable def c2474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178198605152) c2474tll c2474tlr
noncomputable def c2474trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xb5c306801833912e0006d31808019bb5c8d0000c51808001770c1a1a5b5b621469576d885a675db62165a5bb547d9690d751f67a435d47d9e96ed51f699ed6d885
noncomputable def c2474trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x1a56eda5be99dbb696f1a50d7a5bc62c00090fa6b000243e99c35e96f9690ce7eb8696d521a6a67b5486986957521a69696d87e7a7a5b61f9ea675d4869a7a4339fae
noncomputable def c2474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 431367062) c2474trl c2474trr
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 406182981) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x6edb5b5db0d7003000), (unpackWindows 8 2 6 0xa6b9e9969a671a518b006000), c2474t⟩
theorem c2474tll_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tll.values = true := by
  decide +kernel
theorem c2474tlr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tlr.values = true := by
  decide +kernel
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178198605152) c2474tll c2474tlr (by decide +kernel) c2474tll_closed c2474tlr_closed
theorem c2474trl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474trl.values = true := by
  decide +kernel
theorem c2474trr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474trr.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 431367062) c2474trl c2474trr (by decide +kernel) c2474trl_closed c2474trr_closed
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 406182981) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 14118631497
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3c20cf83fe03c4cf100c3c3003f0ccd
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 14134631497
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13ffc000fc033f0fcf0000c0f0303c3c0f3f0
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03cf8303f0ccfc03c20c33433cd0ff34033e
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 14144239497
noncomputable def c2477tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x8e90039d727a400e75c8e16eb6d4238435db509e10d76d42785badb500065db8d3064400d738a5f0035ce27240003000000000c00b240003000060032c5001ab6e34c
noncomputable def c2477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x5db4cc4002b6d33118b00338967a6b6e7ac000003140699c00ce259e95db9eb0031badb708e95db9eb0696b6eb601a55dbad8297eb6eb6000c0d76dc23a6b6e7ac
noncomputable def c2477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178198604640) c2477tll c2477tlr
noncomputable def c2477trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xa67000243c001770c1b0006d31808019badc950000c5180862c00090f1a3adb621468d76d885a675db62163a5bad47d8e90d751f67a435d47d9e96eb51f699eb6d885
noncomputable def c2477trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x1a3ad4869e99eb521a71a35d4869e3a5b61f9f9e96d87e7e99d7521a78e90ce7e7e99dbae96f0066d8963e99c35e96f0060ce44bc68c35e96f1a36eba5be7a4339f9f
noncomputable def c2477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 45550619) c2477trl c2477trr
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 406182981) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x6ebadb5db0d7003000), (unpackWindows 7 2 6 0x9e98e9a671a318b006000), c2477t⟩
theorem c2477tll_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tll.values = true := by
  decide +kernel
theorem c2477tlr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tlr.values = true := by
  decide +kernel
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178198604640) c2477tll c2477tlr (by decide +kernel) c2477tll_closed c2477tlr_closed
theorem c2477trl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477trl.values = true := by
  decide +kernel
theorem c2477trr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477trr.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 45550619) c2477trl c2477trr (by decide +kernel) c2477trl_closed c2477trr_closed
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 406182981) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 14272239497
noncomputable def c2478tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f003cf0f00fcf3c0ff000c3c3033c3ff0
noncomputable def c2478tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcdc3c4ccdcff3ffc03c7ccd
noncomputable def c2478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2478tll c2478tlr
noncomputable def c2478trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0cc03f00c303cf08fc2030b0c20f0bfc2
noncomputable def c2478trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffccfcf3f30ffc3f0cfff3f
noncomputable def c2478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c2478trl c2478trr
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2478t⟩
theorem c2478tll_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tll.values = true := by
  decide +kernel
theorem c2478tlr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tlr.values = true := by
  decide +kernel
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2478tll c2478tlr (by decide +kernel) c2478tll_closed c2478tlr_closed
theorem c2478trl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478trl.values = true := by
  decide +kernel
theorem c2478trr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478trr.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c2478trl c2478trr (by decide +kernel) c2478trl_closed c2478trr_closed
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 14464239497
noncomputable def c2479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c2479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f133343fcfcf00fcf3f3ffc
noncomputable def c2479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2479tll c2479tlr
noncomputable def c2479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30fc033f37fcd0f08303
noncomputable def c2479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2479trl c2479trr
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2479t⟩
theorem c2479tll_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tll.values = true := by
  decide +kernel
theorem c2479tlr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tlr.values = true := by
  decide +kernel
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2479tll c2479tlr (by decide +kernel) c2479tll_closed c2479tlr_closed
theorem c2479trl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trl.values = true := by
  decide +kernel
theorem c2479trr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trr.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2479trl c2479trr (by decide +kernel) c2479trl_closed c2479trr_closed
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 14528239497
noncomputable def c2480tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cfcf003c3fc3ff0f0f3f3033c3c3000c0c303cc3cf0
noncomputable def c2480tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc340cdf03430d3c340f10037ffcf3f03fc00c4c0d
noncomputable def c2480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2480tll c2480tlr
noncomputable def c2480trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03330c303300fc033c0c0c20f08fcdf3343cdff34003
noncomputable def c2480trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfc03f3f0ffc330fcf3f
noncomputable def c2480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2480trl c2480trr
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2480t⟩
theorem c2480tll_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tll.values = true := by
  decide +kernel
theorem c2480tlr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tlr.values = true := by
  decide +kernel
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2480tll c2480tlr (by decide +kernel) c2480tll_closed c2480tlr_closed
theorem c2480trl_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480trl.values = true := by
  decide +kernel
theorem c2480trr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480trr.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2480trl c2480trr (by decide +kernel) c2480trl_closed c2480trr_closed
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 14592239497
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f000f10ffc0fff0003f03cf00cfc00f30000c0f0300c3c0f3f0
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0f030c0fc033f0ff340c020c33403cd03f3403c2
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 14912239497
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cdf0f3730cd003c430cd00f3400fc303f030f0000c0f030cc3c3c0fc
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33ff0cff303fffccc303f00cfc3f33cfccff3c20cf08f3c203cccff33
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 15104239497
noncomputable def c2483tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c0ff0ffc00f000c3c30fcc0cf0
noncomputable def c2483tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfff00f10fc43fc03f0cfcf3f0ffc
noncomputable def c2483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2483tll c2483tlr
noncomputable def c2483trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30ccff33f3cc3c20f34fcdff37c33
noncomputable def c2483trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2483trl c2483trr
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2483t⟩
theorem c2483tll_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tll.values = true := by
  decide +kernel
theorem c2483tlr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tlr.values = true := by
  decide +kernel
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2483tll c2483tlr (by decide +kernel) c2483tll_closed c2483tlr_closed
theorem c2483trl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483trl.values = true := by
  decide +kernel
theorem c2483trr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483trr.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2483trl c2483trr (by decide +kernel) c2483trl_closed c2483trr_closed
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 15168239497
noncomputable def c2484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c2484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337ffc03f3cfc0ff00f1
noncomputable def c2484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2484tll c2484tlr
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcc3ff3cfff30ccffcd0f0bc33fccfc3f
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2484t⟩
theorem c2484tll_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tll.values = true := by
  decide +kernel
theorem c2484tlr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tlr.values = true := by
  decide +kernel
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2484tll c2484tlr (by decide +kernel) c2484tll_closed c2484tlr_closed
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 14272255497
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fffc2f00f3c2c0083c23f08cfd03c70f103f0030f0c3c3cc3f3cfd
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 14086663497
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303df0f40f1c3c403dc3f0c3100c3c3003f3c31
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0ce333bcce3f0bfc2f3f43c2cf080ce
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 14089863497
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f70fc00c3c3003f3c31
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc038ccef338fc200083c2cf0bfc2
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 14093063497
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40f1c3c4c3d03f30fc00c0c30f0c3c31
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcccef33b03fcf08fc233f7cfd0f0bfc2
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 14105863497
noncomputable def c2489tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0ff303c3c0fc30000c0f030030c0f330
noncomputable def c2489tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7f331ffcc7f0313ffc000fc033f3fc31
noncomputable def c2489tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c2489tlll c2489tllr
noncomputable def c2489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3f7f0fd0f3f430fd3fcf7ff3d3c3f4f33d3f0f7fc3d3c0f7fcf1fcfc7fff1fc0f7f33d
noncomputable def c2489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2489tll c2489tlr
noncomputable def c2489trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0bfffd000083ffd0cff4f3fdfcff4fffd
noncomputable def c2489trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc38fc0eff0380c0e0c038f00efc0383c0e
noncomputable def c2489trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c2489trll c2489trlr
noncomputable def c2489trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc3c3f0ccffffcefcf38ffce0c0fffccefc338fcceffc3bf30e0fc38ff0e3c338f3ce
noncomputable def c2489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c2489trl c2489trr
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2489t⟩
theorem c2489tlll_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tlll.values = true := by
  decide +kernel
theorem c2489tllr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tllr.values = true := by
  decide +kernel
theorem c2489tll_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c2489tlll c2489tllr (by decide +kernel) c2489tlll_closed c2489tllr_closed
theorem c2489tlr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tlr.values = true := by
  decide +kernel
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2489tll c2489tlr (by decide +kernel) c2489tll_closed c2489tlr_closed
theorem c2489trll_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489trll.values = true := by
  decide +kernel
theorem c2489trlr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489trlr.values = true := by
  decide +kernel
theorem c2489trl_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c2489trll c2489trlr (by decide +kernel) c2489trll_closed c2489trlr_closed
theorem c2489trr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489trr.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c2489trl c2489trr (by decide +kernel) c2489trl_closed c2489trr_closed
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 14109063497
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfdf3c00fc00c3c3033c3c31
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30fc33f3cfccce3ff7ffd0f0bcce
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 14118663497
noncomputable def c2491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f8c3ff3f43c233f80f1f0f40fc00c3c30f0c4cfd
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2491t⟩
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  decide +kernel
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 14121863497
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cf1f3c7c3d03f3c3100c3030f0c00f1
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 14125063497
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfef3f43c2f3f80f1f0f40fc00c3c30f0c4cfd
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 14134663497
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f33fbcfefff43fd3ff43c233f40f1f0f40fc00c3c30f0c7cfd
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 14137863497
noncomputable def c2495tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x29d6f6ed297cf5bdbb4002936f6ed297ccdbdbb4cdf336f6ed000a1673bb4a5f259ceed3378800018000000000600cf58000180000c000de5337c9673bb4
noncomputable def c2495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x139b6868cfd80059a6019e000f6b6f9b8003dc500000194c08000000328133f60001235fb48000281a5f20016f3337c8005bccbed20000a0737d800048d
noncomputable def c2495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538236988340) c2495tll c2495tlr
noncomputable def c2495trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x52f39b7b9af9bce6dee60029d6f5b7a97cf5bd6decdf3d6f5b7800a4dbd6dea5f336f5b7a97c96736de000c59cdaf800037ada52cdf259cdb7b37ccdbd6de
noncomputable def c2495trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14bb7adcf7be6edeb73def9b80b3ccf052f39b73def9bce6dcf7019e000163ef9b8000897be6edeb7b9806780b39eebe6e02ce7b814b80b3ccf
noncomputable def c2495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89044737766) c2495trl c2495trr
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538381986214) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x75bd9b7a59cc059b7ad9cda00140018000), (unpackWindows 10 3 5 0x337d99fbcdf34be6f9b82970028033c0030000), c2495t⟩
theorem c2495tll_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tll.values = true := by
  decide +kernel
theorem c2495tlr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tlr.values = true := by
  decide +kernel
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538236988340) c2495tll c2495tlr (by decide +kernel) c2495tll_closed c2495tlr_closed
theorem c2495trl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trl.values = true := by
  decide +kernel
theorem c2495trr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trr.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89044737766) c2495trl c2495trr (by decide +kernel) c2495trl_closed c2495trr_closed
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538381986214) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 14141063497
noncomputable def c2496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c3003f3cfc
noncomputable def c2496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f0f08cfef3fbc3f
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2496t⟩
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tl.values = true := by
  decide +kernel
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tr.values = true := by
  decide +kernel
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 14083471497
noncomputable def c2497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f133c7cf103f30fc00c3030f0c00f1
noncomputable def c2497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff3ce3f3bfceff0bc0e0f0b3c23f083ce
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2497t⟩
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tl.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tr.values = true := by
  decide +kernel
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 14089871497
noncomputable def c2498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fff0bc0ecf0b0020f08fc233f40f1c3c40fc00c3c30c3f3cfd
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2498t⟩
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  decide +kernel
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 14102671497
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d33cf4f0f10c0f7303d003f0c0fc000c3c0303c0c000f1
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fc33ceccf38303f0cf0b33c2cc3f4f00200f08f00e
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 14105871497
noncomputable def c2500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e30fc3c20038c0e03c4cfd00c3c3003f0002
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2500t⟩
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  decide +kernel
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 14109071497
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2f0380f100c3c3003f0cfd
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 14115471497
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3f43c2f0f80f100c3c3003f0cfd
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 14118671497
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cf1f3c7c3d03f3c3100c3030f0c00f1
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 14121871497
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f40fc00c3030f0c00f1
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfe0f0bc3e33f83fe
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 14131471497
noncomputable def c2505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff3f43c2f0fbcfc03c40fc00c3c3033f0cfd
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2505t⟩
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  decide +kernel
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 14134671497
noncomputable def c2506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2f0f80f100c3c3003f0cfd
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2506t⟩
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  decide +kernel
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 14080279497
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43c230fc0f100c3c3003f0cfd
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 14208295497
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c7ffccff0ffcc0c40fcc3f303c00c3c30f0f03fc
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff300fc0330ff3c23f0bcc2f3f4cc20f0bfc2
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 14272295497
noncomputable def c2509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c2509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc0330fccffcf08fc2f3f70020f0bfc2
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2509t⟩
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tl.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tr.values = true := by
  decide +kernel
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 14336295497
noncomputable def c2510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c2510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff003f00cc3f3f0bfc2f3f43c2cf08003
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2510t⟩
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  decide +kernel
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 14464295497
noncomputable def c2511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33fc3c233f7cfdf00fffc0ff0ffcf0f0030f0c0c3c03f00f1
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2511t⟩
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  decide +kernel
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 14528295497
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc03f0cfc00c3c30f0f3cfc
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fc3c2f0f4cfdf3f7c03
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 14656295497
noncomputable def c2513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc03f3f43c230fc0f13ff3ffc03f0030f0c3c3c0ff0cfd
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2513t⟩
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  decide +kernel
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 14784295497
noncomputable def c2514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff0f08cfdf3f7c33fff03fc3ff3c3c00c3c3003f00f1
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  decide +kernel
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 14976295497
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff0f08cfdf3f7c33fff03fc3ff3c3c00c3c3003f00f1
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 15104295497
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc00c3c30f0f0cfc
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc3333f7cfd0f08c3f
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 15168295497
noncomputable def c2517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff0f08cfdf3f7c33fff03fc3ff3c3c00c3c3003f00f1
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2517t⟩
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  decide +kernel
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 15296295497
noncomputable def c2518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff0f08cfdf3f7c33fff03fc3ff3c3c00c3c3003f00f1
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2518t⟩
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  decide +kernel
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 14080303497
noncomputable def c2519tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8be23aadf50cd880037d48be2000df50cd88eab7d4000c000da500030eab6cc00000000600cd480001808bd200006000032eab6cc
noncomputable def c2519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x355755b56c5e000ea95f178003aa5000c01d56d40002eab9998be2baadf50000000328100003aae6640668003aa5
noncomputable def c2519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 882798933972) c2519tll c2519tlr
noncomputable def c2519trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x194c08066aeabac56c5ebaaeb15f17aeabac5019a3aaeb15b178eabac58be201d56f4cd8d5755bd8be355d56f5f178eabac5
noncomputable def c2519trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f17d5758af7c5e01d62bc066d5758af6c5f55d62bc06680758af019a000123db17800048f7c5e000123db1780758af
noncomputable def c2519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89600770) c2519trl c2519trr
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 882750477757) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aba80755d563aac0018000), (unpackWindows 7 3 5 0x117c4cd8be2f6c5e03340030000), c2519t⟩
theorem c2519tll_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tll.values = true := by
  decide +kernel
theorem c2519tlr_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tlr.values = true := by
  decide +kernel
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 882798933972) c2519tll c2519tlr (by decide +kernel) c2519tll_closed c2519tlr_closed
theorem c2519trl_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519trl.values = true := by
  decide +kernel
theorem c2519trr_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519trr.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89600770) c2519trl c2519trr (by decide +kernel) c2519trl_closed c2519trr_closed
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 882750477757) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 14083511497
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c20f380f100c3c3003f0cfd
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 14086711497
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f43c20f380f100c3c3003f00fd
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 14089911497
noncomputable def c2522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce30fc3c200380ce03c4cfd00c3c3003f0002
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2522t⟩
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  decide +kernel
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 14099511497
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc0fce0c0fc03c20c3f43ffd00f3800f1003f00cfc3cfc000303c0c00f303ffc00cf1
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 14105911497
noncomputable def c2524tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4bd37562aa00095d58aa84bd38adeaa12f4deb7aa800257adeaa000962b7aa84bd2aadeaa12f48077aa8002401deaa12f4800018000000000600cd48000180000c000da500092ab7aa8
noncomputable def c2524tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f48ef57dc33535bd5f712f4e1557dc4bd37555f70cd4e1557dc33523bd5f70cd480037dc4bd2000df7000356f56c400258562aa00030ef56c4000cac55b10cd4dd557dc
noncomputable def c2524tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302685125288) c2524tlll c2524tllr
noncomputable def c2524tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19b7556e95a97dd55ba56a5e000ee940000003281019a000ee95e978003ba53352ac2ab80cd4d6eaae04bd35baab80cd48eeaae03352ac55f712f4ab157dc4bd23baab812f4ab0aae0
noncomputable def c2524tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b158c900000194c080000ef58c96a5eac56e95e97ab15ba500015bd6325e978ef5ba56a5f5bd6e95e97e155ba5019b8556e95a97e155ba56a5e3bd6e95e97d6f5ba5
noncomputable def c2524tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102350142373) c2524tlrl c2524tlrr
noncomputable def c2524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302674233308) c2524tll c2524tlr
noncomputable def c2524trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7a5eac2b0980030077536019aac2b099a97d6eac267a5f5bab099a97ab0ac267a5e3bab0980668eeac266a5e3bab09800056ea91a00018ac4c080000eea91a0000ac2a468066d6eac26
noncomputable def c2524trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f4dd5853e335385614f92f4e2b753e4bd37add4f8cd4e2b753e335375614f8cd4aab753e4bd2aadd4f8cd4807753e000d75614d800361585364bd201dd4f8cd4deb753e
noncomputable def c2524trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 850097462) c2524trll c2524trlr
noncomputable def c2524trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e9780774d7019aaadd35c06680774d76a5eac2935de97ab0a4d76a5e01dd35de978eea4d76a5f5ba935de97800048f019a000123da97800048f6a5e3ba935de97d6ea4d7
noncomputable def c2524trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a97e1584d77a5f856135de97dd584d7019b756135da97dd584d7019b856135c066e2b74d76a5f8add35da97deb74d77a5eaadd35c066deb74d77a5f7add35de97e2b74d7
noncomputable def c2524trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1827419157719) c2524trrl c2524trrr
noncomputable def c2524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302685123902) c2524trl c2524trr
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99291906) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xc2b1756315bdeb7556e01dd58ad6f51deb8556eaaab0aadd43ba80018000), (unpackWindows 7 3 5 0xf4bda9780cd4bd266a40030000), c2524t⟩
theorem c2524tlll_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tlll.values = true := by
  decide +kernel
theorem c2524tllr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tllr.values = true := by
  decide +kernel
theorem c2524tll_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302685125288) c2524tlll c2524tllr (by decide +kernel) c2524tlll_closed c2524tllr_closed
theorem c2524tlrl_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tlrl.values = true := by
  decide +kernel
theorem c2524tlrr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tlrr.values = true := by
  decide +kernel
theorem c2524tlr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102350142373) c2524tlrl c2524tlrr (by decide +kernel) c2524tlrl_closed c2524tlrr_closed
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302674233308) c2524tll c2524tlr (by decide +kernel) c2524tll_closed c2524tlr_closed
theorem c2524trll_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trll.values = true := by
  decide +kernel
theorem c2524trlr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trlr.values = true := by
  decide +kernel
theorem c2524trl_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 850097462) c2524trll c2524trlr (by decide +kernel) c2524trll_closed c2524trlr_closed
theorem c2524trrl_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trrl.values = true := by
  decide +kernel
theorem c2524trrr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trrr.values = true := by
  decide +kernel
theorem c2524trr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1827419157719) c2524trrl c2524trrr (by decide +kernel) c2524trrl_closed c2524trrr_closed
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302685123902) c2524trl c2524trr (by decide +kernel) c2524trl_closed c2524trr_closed
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99291906) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 14115511497
noncomputable def c2525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f3ff83c20ffbffe33f7cfc03c40fc00c3c3033f3cfd
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2525t⟩
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  decide +kernel
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 14118711497
noncomputable def c2526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c20ff80f100c3c3003f0cfd
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2526t⟩
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  decide +kernel
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 14121911497
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f40fc00c3030f0c00f1
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfe0f0bc3e33f83fe
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 14134711497
noncomputable def c2528tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9be63aadf50cd980037d49be6000df50cd98eab7d4000c000da500030eab6c400000000600cd480001809bd200006000032eab6c4
noncomputable def c2528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b378eabacd6cde000ea95f378003aa5019a3aaeb340002eab8999be6baadf50000000328100003aae2640668003aa5
noncomputable def c2528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 883067369428) c2528tll c2528tlr
noncomputable def c2528trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x336755d56f800355755b6336601d56fa6f980755be00000194c080005571302019abaaeb35b37aeabacd7cdebaaeb3400300755b6
noncomputable def c2528trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f37d5759af7cde01d66bc066d5759af6cdf55d66bc06680759af019a000123db37800048f7cde000123db3780759af
noncomputable def c2528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678404371902) c2528trl c2528trr
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145217329869) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aba80755d563aac0018000), (unpackWindows 7 3 5 0x137cccd9be6f6cde03340030000), c2528t⟩
theorem c2528tll_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tll.values = true := by
  decide +kernel
theorem c2528tlr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tlr.values = true := by
  decide +kernel
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 883067369428) c2528tll c2528tlr (by decide +kernel) c2528tll_closed c2528tlr_closed
theorem c2528trl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528trl.values = true := by
  decide +kernel
theorem c2528trr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528trr.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678404371902) c2528trl c2528trr (by decide +kernel) c2528trl_closed c2528trr_closed
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145217329869) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 14080319497
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fc3c230fc3ff33f7cfc03c40fc00c3c3033f3cfd
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 15427367497
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c40fc00c3030c0f30fc
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff3ce300ccce0f0b3c23f083ce
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 15491367497
noncomputable def c2531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3338c03cf08cc20f08fc203c7031f0c40fc00c303cc3f30f1
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2531t⟩
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  decide +kernel
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 15555367497
noncomputable def c2532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3f3f083c2cf08ccec3c7c3103c40fc00c303cc3f3002
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2532t⟩
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  decide +kernel
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 15619367497
noncomputable def c2533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc00cc03333b3c23f08003c3c7c3103c40fc00c303cc3f03c2
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2533t⟩
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  decide +kernel
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 15747367497
noncomputable def c2534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3f3f083c2cf08cce03c70fcf0c703c00c003c03f30f1
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2534t⟩
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  decide +kernel
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 15875367497
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3338c03003b3c23f0b00ec3c7c3103c40fc00c303cc3f03c2
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 15939367497
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c40fc00c003cc0f30fc
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300c03fc0ff0cecf08fc20338cce
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 16131367497
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330fcfc20f0b3c2333bc3103c40fc00c303cc3f30f1
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 16195367497
noncomputable def c2538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f0080f1c3c4cf103f30fc00c3030c0f3c31
noncomputable def c2538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330ff3ce3f3bfce333bccecf08fc2ff083ce
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2538t⟩
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tl.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tr.values = true := by
  decide +kernel
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 16259367497
noncomputable def c2539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc33f0cccce3f0bfc2f3383c203c70f1c3f0030c0f00fcf0c73c2
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2539t⟩
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  decide +kernel
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 16387367497
noncomputable def c2540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330fcfc20f0b3c2333bc3103c40fc00c303cc3f30f1
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2540t⟩
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  decide +kernel
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 16515367497
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fccce30cc0cecf08fc2c33b0f1f0c40f103f003000f303cc3f03c2
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 15366575497
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338c3f0f0b3c23f080f1c3c70fc00c00fcf0c700d
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 15366591497
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce30ff3c200083c23f080f1c3c70fc00c00fcf0c700d
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 15366615497
noncomputable def c2544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4f3000c0c300cc00fc
noncomputable def c2544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfce30fc3c2cc340cdc334cce
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2544t⟩
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tl.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tr.values = true := by
  decide +kernel
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 15366663497
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0ce3338fc20f0b3c2033803d03c70f130c403003f30fcf0c703d
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 15366695497
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc703df0c4ffcfff00f1f3f00fc33f3cf000c0cf00fc03fc
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fc3c23338ffdf3f43fdfff7cce
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 15366703497
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f1c0f7c3df0c40f100c00fc0ff0cf1
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3ce30fccfffff43c2f3f43fd3ff4cce
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 15369767497
noncomputable def c2548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce30fcfc20f0b3c2c0380f1c3c70fc00c00fcf0c4002
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2548t⟩
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  decide +kernel
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 15372967497
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03fc0ff0ce3f080ce33383c203c70f130c403003f30fcf0c73c2
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 15763367497
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f08cce330fc3100c033c03f00f1
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 15891367497
noncomputable def c2551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff13f3c4f3f1003c4f3313fcc4f0f13c0c400fc033f0033c000c00c3003cf0fc31
noncomputable def c2551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc3f3f0c0fc33c30ff0c3c3f0c30c33ce0ff3830ce00c380f0e0f3383cc3
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2551t⟩
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tl.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tr.values = true := by
  decide +kernel
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 15955367497
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc43ff10f3c430f1033c433f13c0c400fc033f0033c000c00f3003cf000f1
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f0fcfc303f0cf0c3fc300cfc3fce0c30c03ce00f0830ce03f383cc3
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 16211367497
noncomputable def c2553tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c00cf0333c3ccf0f03c000c3c0300c0f3f03c
noncomputable def c2553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c400f13c3c400fc0fcf0ff3cffcf0f031
noncomputable def c2553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c2553tll c2553tlr
noncomputable def c2553trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cefc33833ce3cf3830ce00f08f00efc038f0ce
noncomputable def c2553trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcf3f3fcfcff0f3fc0cc30f33c3cc33f3
noncomputable def c2553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2553trl c2553trr
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2553t⟩
theorem c2553tll_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tll.values = true := by
  decide +kernel
theorem c2553tlr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tlr.values = true := by
  decide +kernel
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c2553tll c2553tlr (by decide +kernel) c2553tll_closed c2553tlr_closed
theorem c2553trl_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553trl.values = true := by
  decide +kernel
theorem c2553trr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553trr.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2553trl c2553trr (by decide +kernel) c2553trl_closed c2553trr_closed
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 16275367497
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33ccccef33bcf303c40fcf0c4f3c00c033cfcf03c2
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 16531367497
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f13ffc4f031003c40cf103cf000fc000c00f3000cf00cfc
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc33f30ffcc303f0ff3830f30c33803ce03f383cf3
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 15382583497
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c233380f100c00fcf0c430d
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 15382615497
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c4f3f13fcc400f13c3c4f0313f0c400fc000c00c30033f0f331
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc3fce0c0fc3c3f0c3383cce00c340f0d00f0833ce
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 15382631497
noncomputable def c2558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430df3c7ff10037c31fcc40fc00c03300ff00f1
noncomputable def c2558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3f38c3f3cfcc0e3c38002f337fcd0f08cce
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2558t⟩
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tl.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tr.values = true := by
  decide +kernel
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 15382655497
noncomputable def c2559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33df3f3c3103c40fc00c0cf0f3c0cfc
noncomputable def c2559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bcce30ffffdfcf43fd3ff43c2
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2559t⟩
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tl.values = true := by
  decide +kernel
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tr.values = true := by
  decide +kernel
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
