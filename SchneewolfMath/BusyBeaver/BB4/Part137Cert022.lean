import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1746M : Machine 4 := unpackMachine4 20517315397
noncomputable def c1746tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0f0f0fc3c3f330000c3f030ff0c3ff30
noncomputable def c1746tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc03ff03ffc3f3f0ff3c033f03cfc00ff0
noncomputable def c1746tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1746tlll c1746tllr
noncomputable def c1746tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf303cccff33030ccff033f30cffc33f0cc
noncomputable def c1746tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3433cd3cf34f0cd0030403c103f04fccd
noncomputable def c1746tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c1746tlrl c1746tlrr
noncomputable def c1746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c1746tll c1746tlr
noncomputable def c1746trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f833f20ffc830f23ff34033203cc83cf2
noncomputable def c1746trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0fcfffef00fcfcfe3ccf8ff3e3c3f8f3fe
noncomputable def c1746trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1746trll c1746trlr
noncomputable def c1746trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ffc0fff33ffcc3fff33fc03fff0fffc0ff3fcfcc0ff3ccfcfc3f00cffc33ff3cfcccff
noncomputable def c1746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248895) c1746trl c1746trr
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1746t⟩
theorem c1746tlll_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tlll.values = true := by
  decide +kernel
theorem c1746tllr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tllr.values = true := by
  decide +kernel
theorem c1746tll_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1746tlll c1746tllr (by decide +kernel) c1746tlll_closed c1746tllr_closed
theorem c1746tlrl_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tlrl.values = true := by
  decide +kernel
theorem c1746tlrr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tlrr.values = true := by
  decide +kernel
theorem c1746tlr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c1746tlrl c1746tlrr (by decide +kernel) c1746tlrl_closed c1746tlrr_closed
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c1746tll c1746tlr (by decide +kernel) c1746tll_closed c1746tlr_closed
theorem c1746trll_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746trll.values = true := by
  decide +kernel
theorem c1746trlr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746trlr.values = true := by
  decide +kernel
theorem c1746trl_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1746trll c1746trlr (by decide +kernel) c1746trll_closed c1746trlr_closed
theorem c1746trr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746trr.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248895) c1746trl c1746trr (by decide +kernel) c1746trl_closed c1746trr_closed
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 20517315457
noncomputable def c1747tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1de95ed6bbac01de9dad6bbac01de906d6bbac01de902d6bbac000000000018001de90000018001de90016bbac01de95ad6bbac
noncomputable def c1747tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x70016b8c801de95ef6b8b001de9def6b8b001de9daf6b8b001de90036b8b001de902f6b8b001de95af6b8b001de906f6b8b0
noncomputable def c1747tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32890303200172) c1747tllll c1747tlllr
noncomputable def c1747tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3bd370017b8e0000efded6b8d03bd370001b8e0000ef06d6b8d0000005ad6b8c800007dad6b8c8000ef0000b8d0000ef5ed6b8d0
noncomputable def c1747tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3bd375af7b8e03bd370037b8e03bd3702f7b8e03bd375ed7b8e03bd375ad7b8e03bd37dad7b8e03bd3706d7b8e03bd37ded7b8e0
noncomputable def c1747tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1052468898674912) c1747tllrl c1747tllrr
noncomputable def c1747tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 47626440) c1747tlll c1747tllr
noncomputable def c1747tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xef00003a250000002d7191d000005ad7191d00000000032013bd3706f7b8e03bd375ef7b8e03bd37def7b8e0000005ad71201
noncomputable def c1747tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3bd3706d6bc2d3bd375ad6bc2d3bd37dad6bc2d3bd370016bc2d000ef5ed71a25000efded71a253bd370000bc2d3bd3702d6bc2d
noncomputable def c1747tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1026611943973) c1747tlrll c1747tlrlr
noncomputable def c1747tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1de95ef7165d01de9daf7165d01de906f7165d01de902f7165d00007dad7193d01de90037165d01de95af7165d3bd37def6bc2d3bd3706f6bc2d3bd375ef6bc2d3bd375af6bc2d3bd37ded6bc2d3bd370036bc2d3bd3702f6bc2d3bd37daf6bc2d000070017193d
noncomputable def c1747tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1052470442114093) c1747tlrl c1747tlrr
noncomputable def c1747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1052472524650720) c1747tll c1747tlr
noncomputable def c1747trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xefdad6b4c6000ef02d6b4c6000ef5ad6b4c600007000037920000000064382000005ae24382000ef0000048e000075ad71792
noncomputable def c1747trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7a6f85ed6bdaf7a6f8dad6bdaf7a6f806d6bdaf7a6f802d6bdaf7a6f800000daf7a6f80000bdaf7a6f80016bdaf7a6f85ad6bdaf
noncomputable def c1747trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32933809227151) c1747trlll c1747trllr
noncomputable def c1747trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7a6f80001bdaf7a6f85ef6bdaf7a6f8def6bdaf7a6f8daf6bdaf7a6f80036bdaf7a6f802f6bdaf7a6f85af6bdaf7a6f806f6bdaf
noncomputable def c1747trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7a6f802f7bdaf7a6f8ded7bdaf7a6f80037bdaf7a6f806d7bdaf7a6f802d7bdaf7a6f85ad7bdaf7a6f8dad7bdaf7a6f85ed7bdaf
noncomputable def c1747trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2153908920630703) c1747trlrl c1747trlrr
noncomputable def c1747trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2153912657690031) c1747trll c1747trlr
noncomputable def c1747trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x125ad6b5c7000120016b5c70001202d6b5c77a6f8def7bdaf7a6f8daf7bdaf7a6f806f7bdaf7a6f85ef7bdaf000f20000b5c7
noncomputable def c1747trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1df406f6b5c701df45af6b5c701df4daf6b5c701df40036b5c7000f206d6b5c7000f25ed6b5c7000f2ded6b5c701df402f6b5c7
noncomputable def c1747trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 80980915655) c1747trrll c1747trrlr
noncomputable def c1747trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3bd2cdef7b5c73bd2c06f7b5c73bd2c5ef7b5c73bd2c5af7b5c73bd2c0037b5c73bd2c02f7b5c73bd2cdaf7b5c73bd2c5ed7b5c73bd2cdad7b5c73bd2c06d7b5c73bd2c02d7b5c701df4def6b5c73bd2c0001b5c73bd2c0017b5c73bd2c5ad7b5c73bd2cded7b5c7
noncomputable def c1747trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32935402452423) c1747trrl c1747trrr
noncomputable def c1747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2153910445260207) c1747trl c1747trr
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32890305320541) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 33 4 5 0xdef7b5ef7b06f7bdaf7b5af7b02f7b0037bded7b5ed7b06d7bdad7b5ad7b02d7b0017b0001b5ad71def6b5ef6b06f6bdaf6b5af6b02f6b0036bded6b5ed6b06d6bdad6b5ad6b02d6b0016b0000b0000300000), (unpackWindows 5 4 5 0x3bd37000ef01de90000700000), c1747t⟩
theorem c1747tllll_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tllll.values = true := by
  decide +kernel
theorem c1747tlllr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tlllr.values = true := by
  decide +kernel
theorem c1747tlll_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32890303200172) c1747tllll c1747tlllr (by decide +kernel) c1747tllll_closed c1747tlllr_closed
theorem c1747tllrl_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tllrl.values = true := by
  decide +kernel
theorem c1747tllrr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tllrr.values = true := by
  decide +kernel
theorem c1747tllr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1052468898674912) c1747tllrl c1747tllrr (by decide +kernel) c1747tllrl_closed c1747tllrr_closed
theorem c1747tll_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 47626440) c1747tlll c1747tllr (by decide +kernel) c1747tlll_closed c1747tllr_closed
theorem c1747tlrll_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tlrll.values = true := by
  decide +kernel
theorem c1747tlrlr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tlrlr.values = true := by
  decide +kernel
theorem c1747tlrl_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1026611943973) c1747tlrll c1747tlrlr (by decide +kernel) c1747tlrll_closed c1747tlrlr_closed
theorem c1747tlrr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tlrr.values = true := by
  decide +kernel
theorem c1747tlr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1052470442114093) c1747tlrl c1747tlrr (by decide +kernel) c1747tlrl_closed c1747tlrr_closed
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1052472524650720) c1747tll c1747tlr (by decide +kernel) c1747tll_closed c1747tlr_closed
theorem c1747trlll_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747trlll.values = true := by
  decide +kernel
theorem c1747trllr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747trllr.values = true := by
  decide +kernel
theorem c1747trll_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32933809227151) c1747trlll c1747trllr (by decide +kernel) c1747trlll_closed c1747trllr_closed
theorem c1747trlrl_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747trlrl.values = true := by
  decide +kernel
theorem c1747trlrr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747trlrr.values = true := by
  decide +kernel
theorem c1747trlr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2153908920630703) c1747trlrl c1747trlrr (by decide +kernel) c1747trlrl_closed c1747trlrr_closed
theorem c1747trl_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2153912657690031) c1747trll c1747trlr (by decide +kernel) c1747trll_closed c1747trlr_closed
theorem c1747trrll_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747trrll.values = true := by
  decide +kernel
theorem c1747trrlr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747trrlr.values = true := by
  decide +kernel
theorem c1747trrl_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 80980915655) c1747trrll c1747trrlr (by decide +kernel) c1747trrll_closed c1747trrlr_closed
theorem c1747trrr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747trrr.values = true := by
  decide +kernel
theorem c1747trr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32935402452423) c1747trrl c1747trrr (by decide +kernel) c1747trrl_closed c1747trrr_closed
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2153910445260207) c1747trl c1747trr (by decide +kernel) c1747trl_closed c1747trr_closed
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 3) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32890305320541) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 20517315497
noncomputable def c1748tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3816b8c83bd20065ad0ef481796b43bd2b5e5ad0ef4816bbac00000000600ef480001803bd2002eeb0ef4ad6bbac
noncomputable def c1748tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3817193d0000b5c48040002d7191d01de000e894ef4ad796dc01de002e340ef480196dc3bd205e5b700000003201
noncomputable def c1748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47626440) c1748tll c1748tlr
noncomputable def c1748trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e9b800bcaf01deb5ad318efa000058f7a6e00032bc003ad717920000b890e08077800048e000e000de48077816b4c6
noncomputable def c1748trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a5ab5af39de96800bce77a5a05af39c0092d6b5c77a6eb5af2bc079000b5c7002405ad71de968000ce7
noncomputable def c1748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2103327505583) c1748trl c1748trr
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x16b8ad6b02d6002c0018000), (unpackWindows 4 3 5 0x1de77a40038000), c1748t⟩
theorem c1748tll_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tll.values = true := by
  decide +kernel
theorem c1748tlr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tlr.values = true := by
  decide +kernel
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47626440) c1748tll c1748tlr (by decide +kernel) c1748tll_closed c1748tlr_closed
theorem c1748trl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trl.values = true := by
  decide +kernel
theorem c1748trr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trr.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2103327505583) c1748trl c1748trr (by decide +kernel) c1748trl_closed c1748trr_closed
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 20517315597
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f34f0cd0cf3400c10fff3fffc03f0433fcfc0f3f0fc0cfc00030fc0c0f0f003fc3f3fc
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3cffc0fff3c3ffc03f303fc03ff3cff8f03e3c3f833f203cc830f20ffc8fffe
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 21797315297
noncomputable def c1750tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1e3907fff7b001e3dfffebd2c01e390001f7b001e39003ff7b001e3d003ebd2c000000000018001e290000018001e3d0000bd2c01e3d07febd2c
noncomputable def c1750tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3201000f507feb7c8000f5fffeb7c800015ffd6b7c8000f50000b7c8000150016b7c80001507d6b7c8000f5003eb7c8
noncomputable def c1750tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33234456934320) c1750tlll c1750tllr
noncomputable def c1750tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xfad6b959000f10000b959000070016b9590000002d6b9590000707d6fb55000070016fb550000002d6fb5500000fad6fb5500007ffd6fb55
noncomputable def c1750tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1e3d0001f669000f107fefb65000f1fffefb65000f1fffeb95900007ffd6b959000f1003eb959000f107feb959000f1003efb65
noncomputable def c1750tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30196283737) c1750tlrl c1750tlrr
noncomputable def c1750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1035087133477) c1750tll c1750tlr
noncomputable def c1750trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xf10016beae00007000038920000002d72a9e00000fad72a9e000005ad7238201e3d07fff66901e3dfffff6690000000064382000f10000048e
noncomputable def c1750trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf107feccf600007fad6b8ca000f1003eccf600007ffd72ac6000f1ffd6beae0000700172ac60000707d72ac60000702d6b8ca
noncomputable def c1750trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1035218632366) c1750trll c1750trlr
noncomputable def c1750trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x160016b5bf3c7baffffffaf000f60000b5bf3c7ba003fffaf01e360000058f3c7ba00000faf3c7ba0001ffaf3c7ba07ffffaf
noncomputable def c1750trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1e36fffff5bf01e36003ff5bf01e3607fff5bf000f6fffeb5bf00016ffd6b5bf000f6003eb5bf000f607feb5bf01e360001f5bf
noncomputable def c1750trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 94620792255) c1750trrl c1750trrr
noncomputable def c1750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1039382007030) c1750trl c1750trr
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33247346030185) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0xfffff07fff003ff0001ffffeb07feb003ebffd6b07d6bfad6b02d6b0016b0000b0000300000), (unpackWindows 4 4 5 0x1e3d000f10000700000), c1750t⟩
theorem c1750tlll_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750tlll.values = true := by
  decide +kernel
theorem c1750tllr_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750tllr.values = true := by
  decide +kernel
theorem c1750tll_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33234456934320) c1750tlll c1750tllr (by decide +kernel) c1750tlll_closed c1750tllr_closed
theorem c1750tlrl_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750tlrl.values = true := by
  decide +kernel
theorem c1750tlrr_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750tlrr.values = true := by
  decide +kernel
theorem c1750tlr_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30196283737) c1750tlrl c1750tlrr (by decide +kernel) c1750tlrl_closed c1750tlrr_closed
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1035087133477) c1750tll c1750tlr (by decide +kernel) c1750tll_closed c1750tlr_closed
theorem c1750trll_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750trll.values = true := by
  decide +kernel
theorem c1750trlr_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750trlr.values = true := by
  decide +kernel
theorem c1750trl_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1035218632366) c1750trll c1750trlr (by decide +kernel) c1750trll_closed c1750trlr_closed
theorem c1750trrl_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750trrl.values = true := by
  decide +kernel
theorem c1750trrr_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750trrr.values = true := by
  decide +kernel
theorem c1750trr_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 94620792255) c1750trrl c1750trrr (by decide +kernel) c1750trrl_closed c1750trrr_closed
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1039382007030) c1750trl c1750trr (by decide +kernel) c1750trl_closed c1750trr_closed
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 3) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33247346030185) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 21797315497
noncomputable def c1751tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x15ffd6b7c8000f50000b7c8000150016b7c80001507d6b7c801e3d003ebdac01e3d07febdac000000000018001e290000018001e3d0000bdac01e3dfffebdac
noncomputable def c1751tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1e3d0001f93101e39fffff7c80000000003201000f100003b2501e39003ff7c8000f507feb7c8000f5fffeb7c801e390001f7c801e3907fff7c8
noncomputable def c1751tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1052271097800) c1751tlll c1751tllr
noncomputable def c1751tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2d6b95900007ffd6fb55000f10000b959000070016b9590000002d6fb5500000fad6fb5501e3d07fff93101e3dfffff931000070016fb550000707d6fb55
noncomputable def c1751tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1e3d0001f66d000f1003efb65000f107fefb65000f1fffefb65000f107feb9590000707d6b95900007ffd6b959000f1003eb959000f1fffeb959
noncomputable def c1751tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4208376153) c1751tlrl c1751tlrr
noncomputable def c1751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33247346030897) c1751tll c1751tlr
noncomputable def c1751trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xf107d6beae0000002d72a9e00000fad72a9e000f10016beae000005ad72382000f10000048e01e3d07fff66d01e3dfffff66d00000000643820000700003892
noncomputable def c1751trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1e360000058f000f1003f2cf6000f107ff2cf6000f1ffff2cf60000702d6b8ca0000700172ac60000707d72ac600007ffd72ac600007fad6b8ca
noncomputable def c1751trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1039379381934) c1751trll c1751trlr
noncomputable def c1751trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xf607feb5bf0001607d6b5bf00016ffd6b5bf000f6003eb5bf3c7bbffffffaf000f60000b5bf3c7bb0001ffaf3c7bb003fffaf3c7bb07ffffaf000160016b5bf
noncomputable def c1751trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3c7acffffffff3c7ac0001ffff3c7ac003fffff3c7ac07ffffff01e36fffff5bf01e360001f5bf01e36003ff5bf01e3607fff5bf3c7ac00000fff
noncomputable def c1751trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1060856837567) c1751trrl c1751trrr
noncomputable def c1751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1064030902947759) c1751trl c1751trr
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33247346030189) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0xfffff07fff003ff0001ffffeb07feb003ebffd6b07d6bfad6b02d6b0016b0000b0000300000), (unpackWindows 4 4 5 0x1e3d000f10000700000), c1751t⟩
theorem c1751tlll_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751tlll.values = true := by
  decide +kernel
theorem c1751tllr_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751tllr.values = true := by
  decide +kernel
theorem c1751tll_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1052271097800) c1751tlll c1751tllr (by decide +kernel) c1751tlll_closed c1751tllr_closed
theorem c1751tlrl_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751tlrl.values = true := by
  decide +kernel
theorem c1751tlrr_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751tlrr.values = true := by
  decide +kernel
theorem c1751tlr_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4208376153) c1751tlrl c1751tlrr (by decide +kernel) c1751tlrl_closed c1751tlrr_closed
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33247346030897) c1751tll c1751tlr (by decide +kernel) c1751tll_closed c1751tlr_closed
theorem c1751trll_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751trll.values = true := by
  decide +kernel
theorem c1751trlr_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751trlr.values = true := by
  decide +kernel
theorem c1751trl_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1039379381934) c1751trll c1751trlr (by decide +kernel) c1751trll_closed c1751trlr_closed
theorem c1751trrl_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751trrl.values = true := by
  decide +kernel
theorem c1751trrr_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751trrr.values = true := by
  decide +kernel
theorem c1751trr_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1060856837567) c1751trrl c1751trrr (by decide +kernel) c1751trrl_closed c1751trrr_closed
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1064030902947759) c1751trl c1751trr (by decide +kernel) c1751trl_closed c1751trr_closed
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 3) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33247346030189) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 23077315217
noncomputable def c1752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf2f3cbc3e3337ccd00c3c300304332
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1752t⟩
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  decide +kernel
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 24485315217
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8ccdf33403203070c100c3c30000700d
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ffc3e000ccc3fcc8cf20ccb3323ccbcf2
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 24549315217
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f323337ccd0ccb0c10337c3000c0c3003070cd
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0c3330fcc3c0fbc3e33cbcf200f80c3
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 24613315217
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0fccf2f0f8cc33337ccd00c3c300304332
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 24805315217
noncomputable def c1756tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1c000b790510001cf000003609400001c000b4943d0000002de2d2100473dd84b2cb2db780000000000031004000000b78b4941d1cf7610002cb6de000075cb2cb78d401cf76100000b6de000005c000b78d400000000000000c0001cf240000003000001d700b2de350073dd8402cb2db78
noncomputable def c1756tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1cf000000243800001c00000cf1200000078b4841c0801cf74b2cb6d8850000000000c41c08000001e2de407020073dd0002db621400073c02cb494750001cf2cb2d251d400000002de3585d0001cf2cb2de4144000000b78b790510000072cb78d617401cf7402cb6d885
noncomputable def c1756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 127269221142609) c1756tll c1756tlr
noncomputable def c1756trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x75000002de4b0001d800b2de2cdc000760b2cb78b370073d80000002c3c00073c02de2dd7a0001cf2cb78b75e8000060000b78b370001cf00b78b752800001cb2de4173e0000072de2de3d0801cf7402cb7a12e00000000b7905c7801cf74000b7a12e0073dd2cb2de84b800073cb2de2dd4a
noncomputable def c1756trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1cf75800b2cb2dbc73dd60b2cb2cb6f1cf75800000b2dbc00000002de2d2630000072cb78b498c73dd60000b2cb6f0073dd00b2cb498c00073c00002d2630073dd0002cb498c00005002de2de4b0073d400b2cb792c01cf50b2cb2de4b0000142cb78b792c01cf74b2cb2d263
noncomputable def c1756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8150679708425803) c1756trl c1756trr
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1973415087890) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 6 0x2de2de2cb2de00b2de0002de2de2d22cb78b00b78b2cb2cb00b2cb0002cb00000b000003000000), (unpackWindows 4 4 6 0x73dd0001cf000007000000), c1756t⟩
theorem c1756tll_closed : every (GhostNGram.checkLocal c1756M c1756S 3) c1756tll.values = true := by
  decide +kernel
theorem c1756tlr_closed : every (GhostNGram.checkLocal c1756M c1756S 3) c1756tlr.values = true := by
  decide +kernel
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 3) c1756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 127269221142609) c1756tll c1756tlr (by decide +kernel) c1756tll_closed c1756tlr_closed
theorem c1756trl_closed : every (GhostNGram.checkLocal c1756M c1756S 3) c1756trl.values = true := by
  decide +kernel
theorem c1756trr_closed : every (GhostNGram.checkLocal c1756M c1756S 3) c1756trr.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 3) c1756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8150679708425803) c1756trl c1756trr (by decide +kernel) c1756trl_closed c1756trr_closed
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 3) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1973415087890) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 24933315217
noncomputable def c1757tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c1757tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33e0f3c8f03e3f0f803323f334f3cd3ff3430f2
noncomputable def c1757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1757tll c1757tlr
noncomputable def c1757trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f00f0cf3c33ff0cf0c30000c0c0303c0cfcc3
noncomputable def c1757trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff033ffccfff0ffc3f3ff0cfc333ff3cffc0ff
noncomputable def c1757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248895) c1757trl c1757trr
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1757t⟩
theorem c1757tll_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tll.values = true := by
  decide +kernel
theorem c1757tlr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tlr.values = true := by
  decide +kernel
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1757tll c1757tlr (by decide +kernel) c1757tll_closed c1757tlr_closed
theorem c1757trl_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757trl.values = true := by
  decide +kernel
theorem c1757trr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757trr.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248895) c1757trl c1757trr (by decide +kernel) c1757trl_closed c1757trr_closed
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 25125315217
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33233340cdc337ccd30340c1c307c3000c0c303007c0d
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccf303cf0f3f3cf03ef0fbcf2fcc8cf200fb033
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 25189315217
noncomputable def c1759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3c0fccf2f0f8cf33337ccd00c3c300304332
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1759t⟩
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  decide +kernel
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 25253315217
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0cffc0ffffc0fc0ff3f00fcf0ff3c0f803320c3c800c1000c3f0303c334f0f3
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 25573315217
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff3c3cc0ff3f00fc03320c3c800c1000c3f0303c334f03e
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 101331297
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337f0c03070c10c3330c00c3c300030f0c
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30fc3e000c0c3fcc8cf20ccb3323ccbcf2
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 165331297
noncomputable def c1763tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff300c3c3f33003cc0cf30330c3fc30000c0c030fc0c0c330
noncomputable def c1763tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc1c003400c10c3040cc1fffc0330c0f3c3fcf0fcfc03f0c
noncomputable def c1763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1763tll c1763tlr
noncomputable def c1763trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fcd3ff3403cdc0f34f3cd3c3370ccdc0c370f0dc0334fccd
noncomputable def c1763trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c333f0cff3e3030cccc33f0f8033e0c3c83cf23c0f8f33e
noncomputable def c1763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1763trl c1763trr
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199693) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c1763t⟩
theorem c1763tll_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tll.values = true := by
  decide +kernel
theorem c1763tlr_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tlr.values = true := by
  decide +kernel
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1763tll c1763tlr (by decide +kernel) c1763tll_closed c1763tlr_closed
theorem c1763trl_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763trl.values = true := by
  decide +kernel
theorem c1763trr_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763trr.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1763trl c1763trr (by decide +kernel) c1763trl_closed c1763trr_closed
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199693) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 421331297
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103304330cfcfc3fff00fc303f30fc3c00330000c3f0300ccc3fcf0
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3c333f0cc0c33ccf8ff3e3330c30f20f3c8ffcd03334f3cd00cc8f03e
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 485331297
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc10fc0400c10fc33fff00cc303301ff3c03f30fc3c00330000c3f0300ccc3f3f0
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f0ccfc33030cf33e3fcf8ccc33c0f830f20f3c8ffcd03334f3cd00cc80c3e
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 549331297
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30fc3e030ccf23ccbf32f3cbccd0304ccd3c30030f0c030cfc30332
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
