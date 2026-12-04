import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1767M : Machine 4 := unpackMachine4 805331297
noncomputable def c1767tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c03030fc0c30330
noncomputable def c1767tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcc0cf30fccc00f30c3cc3cf30
noncomputable def c1767tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c1767tllll c1767tlllr
noncomputable def c1767tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03f3c3fcf00cfc03cf0cc3c0f0f0fc3c33cf0
noncomputable def c1767tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc0c030330c0c33030c00cfffc0000cc0033c00c
noncomputable def c1767tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1767tllrl c1767tllrr
noncomputable def c1767tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c1767tlll c1767tllr
noncomputable def c1767tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0c3cc33f30c03c30330cc0c30c30cf0c33330c
noncomputable def c1767tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c10c00400c1c0304ff0cf3c303f0ccfc33ff0c
noncomputable def c1767tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c1767tlrll c1767tlrlr
noncomputable def c1767tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc13f307fcc10cf043cc1c3304ccc1f33073cc1
noncomputable def c1767tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33400cdc03343f0dcc034330dccc373f0d
noncomputable def c1767tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1767tlrrl c1767tlrrr
noncomputable def c1767tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1767tlrl c1767tlrr
noncomputable def c1767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c1767tll c1767tlr
noncomputable def c1767trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccdf33343ccdcf3370ccd3c337f0cd03334cccd
noncomputable def c1767trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcdccf34f3cdfcf37c3cd00f3703cd30f3433cd
noncomputable def c1767trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c1767trlll c1767trllr
noncomputable def c1767trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3332c0cc8c332f0ccbffcd0ff373fcd3ff340332
noncomputable def c1767trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf2fc3c83cf2cf3cb30f23cccbf3320c3c8f0f2
noncomputable def c1767trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1767trlrl c1767trlrr
noncomputable def c1767trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c1767trll c1767trlr
noncomputable def c1767trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ec0cf8c33ef0cfbf03e000fb003e3c0f8033e
noncomputable def c1767trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ffcf80033c00cf0f3e3ccfbf33e03cf8ff3e
noncomputable def c1767trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c1767trrll c1767trrlr
noncomputable def c1767trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3f03cc0cf3c33cf00f303ccf0f33003ccc0f3
noncomputable def c1767trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcf0ff333fcfc3f300fcf03f330fcc0ff3
noncomputable def c1767trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c1767trrrl c1767trrrr
noncomputable def c1767trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c1767trrl c1767trrr
noncomputable def c1767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1767trl c1767trr
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1767t⟩
theorem c1767tllll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tllll.values = true := by
  decide +kernel
theorem c1767tlllr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlllr.values = true := by
  decide +kernel
theorem c1767tlll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c1767tllll c1767tlllr (by decide +kernel) c1767tllll_closed c1767tlllr_closed
theorem c1767tllrl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tllrl.values = true := by
  decide +kernel
theorem c1767tllrr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tllrr.values = true := by
  decide +kernel
theorem c1767tllr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1767tllrl c1767tllrr (by decide +kernel) c1767tllrl_closed c1767tllrr_closed
theorem c1767tll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c1767tlll c1767tllr (by decide +kernel) c1767tlll_closed c1767tllr_closed
theorem c1767tlrll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlrll.values = true := by
  decide +kernel
theorem c1767tlrlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlrlr.values = true := by
  decide +kernel
theorem c1767tlrl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c1767tlrll c1767tlrlr (by decide +kernel) c1767tlrll_closed c1767tlrlr_closed
theorem c1767tlrrl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlrrl.values = true := by
  decide +kernel
theorem c1767tlrrr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlrrr.values = true := by
  decide +kernel
theorem c1767tlrr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1767tlrrl c1767tlrrr (by decide +kernel) c1767tlrrl_closed c1767tlrrr_closed
theorem c1767tlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1767tlrl c1767tlrr (by decide +kernel) c1767tlrl_closed c1767tlrr_closed
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c1767tll c1767tlr (by decide +kernel) c1767tll_closed c1767tlr_closed
theorem c1767trlll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trlll.values = true := by
  decide +kernel
theorem c1767trllr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trllr.values = true := by
  decide +kernel
theorem c1767trll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c1767trlll c1767trllr (by decide +kernel) c1767trlll_closed c1767trllr_closed
theorem c1767trlrl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trlrl.values = true := by
  decide +kernel
theorem c1767trlrr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trlrr.values = true := by
  decide +kernel
theorem c1767trlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1767trlrl c1767trlrr (by decide +kernel) c1767trlrl_closed c1767trlrr_closed
theorem c1767trl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c1767trll c1767trlr (by decide +kernel) c1767trll_closed c1767trlr_closed
theorem c1767trrll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trrll.values = true := by
  decide +kernel
theorem c1767trrlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trrlr.values = true := by
  decide +kernel
theorem c1767trrl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c1767trrll c1767trrlr (by decide +kernel) c1767trrll_closed c1767trrlr_closed
theorem c1767trrrl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trrrl.values = true := by
  decide +kernel
theorem c1767trrrr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trrrr.values = true := by
  decide +kernel
theorem c1767trrr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c1767trrrl c1767trrrr (by decide +kernel) c1767trrrl_closed c1767trrrr_closed
theorem c1767trr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c1767trrl c1767trrr (by decide +kernel) c1767trrl_closed c1767trrr_closed
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1767trl c1767trr (by decide +kernel) c1767trl_closed c1767trr_closed
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 869331297
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c1c304ccdcc30f0c00c3c300c33f0c
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330fbc3e03cccf2ccc8f32fccbcf2
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 1061331297
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103307fff00cc303f0c0cfc3f3f0000c3f03003cc03ff0
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fccff3e303ccccf30c3c83cf203f34ffcd00cc8f03e
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 1125331297
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c10ff0400c10cc303f0c03307f3f00ffc00f30000c3f0300cfc3fff0
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcccff33fcf8c0f3333cc3cf23c0f8033203f34ffcd0c3c80f3e
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 1189331297
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80c13337ccd0c30f0c00c3c30f033f0c
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfcfec0cc0f3ffcbc3ef3c83f23fc8cfe
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 1317331397
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c00307f3f0fffc0330c03cc3f0f0000c3f03000cc3fcf0
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cf03e3ccf8ff3e00cc830f23c334f3cd3ff343cf2
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 2597331397
noncomputable def c1773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c8fc32fc33400c13c3340c3230c07f30c00c04330c000c3f0303cc33c301
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0fff03c0c0f3c0fbf03e0f03c30f23c3c8f33200cc83332fcccbf0f2
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1773t⟩
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773tl.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 3877331397
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f00cc830f23c0f800c1000c3f0300cc30f0cd
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 7717331397
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000c1fcfc3fff00cc33ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3e0303cf03e3f0f8f33e00cc830f23f334f3cd3ff343cf2
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 8997331397
noncomputable def c1776tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x320100012850805f95c29283c6e5601da0f1f95807683c000f0a4a0d0003807683400000000600ed480001805bd20000601b95c29283c
noncomputable def c1776tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcade0001238000006438200010a10e08076800048ecadf2852594076da1496501da000ec972b78003b2501db28525972b7da14965
noncomputable def c1776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94454273) c1776tll c1776tlr
noncomputable def c1776trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f95da147ca01db4943349b95ca147ca7e572851f29b95da147ca5bf30a49708edc80765c2000f2851a48003da146923b730a497096fc80765c2
noncomputable def c1776trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bf23b428bcedcd250a2f5bf349428bcedc8ed0a2f7e56000df680005250a1f01da3b4334b2b78ed0cd26e56000df680000ed0a1f
noncomputable def c1776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3485318057170) c1776trl c1776trr
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538066) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xed685250a42921da149400018000), (unpackWindows 8 3 5 0x5bf276e72b780ed7e56dcac0038000), c1776t⟩
theorem c1776tll_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tll.values = true := by
  decide +kernel
theorem c1776tlr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlr.values = true := by
  decide +kernel
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94454273) c1776tll c1776tlr (by decide +kernel) c1776tll_closed c1776tlr_closed
theorem c1776trl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trl.values = true := by
  decide +kernel
theorem c1776trr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trr.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3485318057170) c1776trl c1776trr (by decide +kernel) c1776trl_closed c1776trr_closed
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538066) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 14117331397
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000c1fcfc3fff00cc303f30fc3c00330000c3f0300ccc3fcf0
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3e030fc3cf23c0f8f33e3ff3403323c3340ccd3cf3430f2
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 15397331397
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33010fc04330cfcfc3fff00fc303f30fc3c00330000c3f0300ccc3fcf0
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3e030fc0c3e0f3c8f03e3ccf8ffcd00cc80ccd03304f0cd3cf3430f2
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 16677331397
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc8f0cdfc33403323cc33f30c000c3f0300cc3000c1
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0fc0c3f0f0fcfc3ffc3c8f03efccc830f23c3cbf03e
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 20517331397
noncomputable def c1780tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc3f00c033c3fcf0fcfc3ff30003c3fc30000c3f030fccc3f0f0
noncomputable def c1780tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffcc003043cccff333f3ccffc3030cc0cc33f30c0fc33f0cc
noncomputable def c1780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261132) c1780tll c1780tlr
noncomputable def c1780trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f8fc3e0f3c833f20ffc8033203cc8f3cd3c334fccd3ff3430f2
noncomputable def c1780trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfc0c3f3f0fc033f3cff8fffe3fcf8f0fe3f3f8f03f
noncomputable def c1780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1780trl c1780trr
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1780t⟩
theorem c1780tll_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tll.values = true := by
  decide +kernel
theorem c1780tlr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tlr.values = true := by
  decide +kernel
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261132) c1780tll c1780tlr (by decide +kernel) c1780tll_closed c1780tlr_closed
theorem c1780trl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trl.values = true := by
  decide +kernel
theorem c1780trr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trr.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1780trl c1780trr (by decide +kernel) c1780trl_closed c1780trr_closed
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 21797331397
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000c1fcfc3fff00cc33ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3e030fcf03e3f0f8f33e00cc830f23f334f3cd3ff343cf2
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 165331497
noncomputable def c1782tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc3fc3000cc0f330fc0c03c30000c030303c0c0fc30
noncomputable def c1782tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3034c00df0034cc0d0fcf000c1ff3c0033c0ccf00cc1
noncomputable def c1782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1782tll c1782tlr
noncomputable def c1782trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc83ccd3f334f3cd0c334f0cdf0c3400cdf0337cccd
noncomputable def c1782trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c33c30c3cc33f30cf33e0f3c8f03e3f0f830c3
noncomputable def c1782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1782trl c1782trr
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1782t⟩
theorem c1782tll_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tll.values = true := by
  decide +kernel
theorem c1782tlr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tlr.values = true := by
  decide +kernel
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1782tll c1782tlr (by decide +kernel) c1782tll_closed c1782tlr_closed
theorem c1782trl_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782trl.values = true := by
  decide +kernel
theorem c1782trr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782trr.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1782trl c1782trr (by decide +kernel) c1782trl_closed c1782trr_closed
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 229331497
noncomputable def c1783tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xf700078dd001e2d1cf1b9b80000700078bc400007c6e78bc4000009e36e1806ae8d0000058c000000000018001e2d000001803de8d00000180000001e36eb9c
noncomputable def c1783tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x700f1b75d01ef400003c35002f400073c35000f19e373c3500000c6dc320105e8d000039e03de8d00e785ec0000000003201000f100003c35
noncomputable def c1783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 98799422928) c1783tll c1783tlr
noncomputable def c1783trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xf19e36e68e00000db864382000f10000068e01ef40000068e6ad0700000382a35680000038239ce70000038241ce7000003825a0e7000003820000000064382
noncomputable def c1783trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xf79e373a630001700f1ba3b000f700003a63bd1ab00073a63002f4000786ee00007c6dc3892a3574000036ce01ef41cf1b6ce5d1ab00000403
noncomputable def c1783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30064785554) c1783trl c1783trr
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 485603165) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x1cf1b00f1b00e78000789e373000739e36ec6dc30000300000), (unpackWindows 17 4 5 0xf70001701ef4002f4a3574000f13de8d6ae8dbd1ab5d1aba35686ad075a0e741ce739ce70000700000), c1783t⟩
theorem c1783tll_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783tll.values = true := by
  decide +kernel
theorem c1783tlr_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783tlr.values = true := by
  decide +kernel
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 98799422928) c1783tll c1783tlr (by decide +kernel) c1783tll_closed c1783tlr_closed
theorem c1783trl_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783trl.values = true := by
  decide +kernel
theorem c1783trr_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783trr.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30064785554) c1783trl c1783trr (by decide +kernel) c1783trl_closed c1783trr_closed
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 3) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 485603165) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 421331497
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30ccf2f334332f0fbf3c030433c00c3c303cf0ccd
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 485331497
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc340c0d0cc343f3c030f0333c00307f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff0cfcc33cf0c3f033fcf833033c30cfc3e0f3c8f03e00cc8fccd3cf34ffcd0c3c8f33e
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 549331497
noncomputable def c1786tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc033f03cfc0f0f0000c3f03003cc0fcf0
noncomputable def c1786tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400c1033040f3c3ffc3fff00ccf03f3c
noncomputable def c1786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1786tll c1786tlr
noncomputable def c1786trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf83cf23c0f8033203f343fcd3ff3430f2
noncomputable def c1786trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0cf3c30ff0cfcc30fcf8ff3e3c30c33c3
noncomputable def c1786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1786trl c1786trr
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1786t⟩
theorem c1786tll_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tll.values = true := by
  decide +kernel
theorem c1786tlr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tlr.values = true := by
  decide +kernel
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1786tll c1786tlr (by decide +kernel) c1786tll_closed c1786tlr_closed
theorem c1786trl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786trl.values = true := by
  decide +kernel
theorem c1786trr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786trr.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1786trl c1786trr (by decide +kernel) c1786trl_closed c1786trr_closed
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 741331497
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf333cbccd0ccbc3e0304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 805331497
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13cf3f3cf007c3c00c3c3030f033c
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0fbc3333cccf23337ccd0cc8c3e
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 869331497
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cccf2f334332f0fbf3c030433c00c3c303cf0ccd
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 1125331497
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd03f340cc10fcf000c13c337fff00ccf00f30000c3f030fcfc00f3c
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffccfff33f3cc33f33cfccf03e3fcf830f23ff3403320f3c8f0f3
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 2597331597
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c00307fff0ff3c3f3f00ccf3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3e0333cfc3e0f3c8f03e3ccf8ffcd00cc8fccd03c34f0cd3cf3430f2
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 3877331597
noncomputable def c1792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf000c1fffc3f3f00ffc0333cff3c3f0f00f3c00f30000c3f0300c3c033f0
noncomputable def c1792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcf80ccf3ccf8f03e00cf80f3e0c3c8ffcd00cc8f3cd3c33403cd03f343cf2
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1792t⟩
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tl.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tr.values = true := by
  decide +kernel
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 7717331597
noncomputable def c1793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307fff00ccf03f3cfc3c3fcf0000c3f03000cc3f3f0
noncomputable def c1793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cf03e3ccf8ff3e00cc830f23c334f3cd3ff343cf2
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1793t⟩
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tl.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tr.values = true := by
  decide +kernel
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 8997331597
noncomputable def c1794tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6e56f7bdf61b9580037d86e5601bdf61b958def7d8000e01da2d0003d1f68b400000000600ed4800018000011a48600ed4da347c8
noncomputable def c1794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76c68fb25000168d08040005a3491d01da000ec9400000032016e571a3df600768df68e401daf7da3900005243201
noncomputable def c1794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895642888152) c1794tll c1794tlr
noncomputable def c1794trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf490da48076800048e01db1a49238003800369200000190e0800048643823b7237becb4edcbdefb2d3b7347becb40004684382
noncomputable def c1794trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bed1a3701dafb473480000ed1a1f0000fb4687cedcd1f65c63b7201d9718edc8df65c63b72f7d97180768ed1cd2
noncomputable def c1794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034110610) c1794trl c1794trr
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021263149869) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xa3ecf7d86fb0076b4691a49f688ed18d1f47bdef78def00df490c0018000), (unpackWindows 4 3 5 0x3b7203b40038000), c1794t⟩
theorem c1794tll_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tll.values = true := by
  decide +kernel
theorem c1794tlr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tlr.values = true := by
  decide +kernel
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895642888152) c1794tll c1794tlr (by decide +kernel) c1794tll_closed c1794tlr_closed
theorem c1794trl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794trl.values = true := by
  decide +kernel
theorem c1794trr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794trr.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034110610) c1794trl c1794trr (by decide +kernel) c1794trl_closed c1794trr_closed
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021263149869) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 10277331597
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1fffc0333c0fcf3fcf0000c3f030fc3c3f3f0
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3c0f8f33e3fcf830f23cf34ffcd00cc83cf2
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 14117331597
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00cc830f23c0f800c1000c3f0300ccf0f0cd
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 20517331597
noncomputable def c1797tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf00ff0fffc3f03cff3c003f0000c3f030fc3c3f3f0
noncomputable def c1797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f043ffcffff000c1ff3f033fc0fcf3ff3cfc3f3f3fc
noncomputable def c1797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c1797tll c1797tlr
noncomputable def c1797trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf833f20ffc8f03e03cc830f23cf34ffcd00cc83cf2
noncomputable def c1797trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcfcff3cffc0fff3fff8f0ff3c3f8fcfe3cff80cff
noncomputable def c1797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c1797trl c1797trr
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1797t⟩
theorem c1797tll_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tll.values = true := by
  decide +kernel
theorem c1797tlr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tlr.values = true := by
  decide +kernel
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c1797tll c1797tlr (by decide +kernel) c1797tll_closed c1797tlr_closed
theorem c1797trl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797trl.values = true := by
  decide +kernel
theorem c1797trr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797trr.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c1797trl c1797trr (by decide +kernel) c1797trl_closed c1797trr_closed
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 23077331597
noncomputable def c1798tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c3fcf0f03c0ccf0f33cff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1798tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf34fffc00304f0cd0cff0f3fc3c3f03cfc3f3f03ffc
noncomputable def c1798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1798tll c1798tlr
noncomputable def c1798trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f8f33e3fcf830fe00fc80ff200cc830f20f3c8f03e
noncomputable def c1798trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03ff0cffc0fff0c3fc0cff0cff80ffe0fff83cff
noncomputable def c1798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1798trl c1798trr
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1798t⟩
theorem c1798tll_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tll.values = true := by
  decide +kernel
theorem c1798tlr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tlr.values = true := by
  decide +kernel
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1798tll c1798tlr (by decide +kernel) c1798tll_closed c1798tlr_closed
theorem c1798trl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trl.values = true := by
  decide +kernel
theorem c1798trr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trr.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1798trl c1798trr (by decide +kernel) c1798trl_closed c1798trr_closed
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 37339217
noncomputable def c1799tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b9ce72d000f0739cb56d6800382500003839c7407580038256b5a000e09400039ce20100010738805ad4800018000000000600eb480001800000000c80400039ce71d
noncomputable def c1799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b5a3839cd5ad68e0e7356b5b0739cd40758e0e7353ada3839cd4075c1ce7353adb0739cd56d6b9ce73501d6e739cd4eb6b9ce7356b5ae739cd56d6c1ce735
noncomputable def c1799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939984685) c1799tll c1799tlr
noncomputable def c1799trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d6b9ce6ba6b5ae739ae8075b9ce6ba000ee739648003c1ce5923adae739ae8075800048e6b5a000123800000643825b5a01c1cd5ad680707350000e710e080038003592
noncomputable def c1799trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b5a000db09ad680036c23ada01c1ae96d680706ba6b5a01c1ae8eb68e0e6ba5b5a3839ae9ad6c1ce6ba3adb0739ae96d6c1ce6ba01d63839ae9ad68e0e6ba
noncomputable def c1799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31610169018) c1799trl c1799trr
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1011062605621) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x380e0e839ce7380018000), (unpackWindows 6 3 5 0x1ad6adad3ada03ac0038000), c1799t⟩
theorem c1799tll_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tll.values = true := by
  decide +kernel
theorem c1799tlr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tlr.values = true := by
  decide +kernel
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939984685) c1799tll c1799tlr (by decide +kernel) c1799tll_closed c1799tlr_closed
theorem c1799trl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799trl.values = true := by
  decide +kernel
theorem c1799trr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799trr.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31610169018) c1799trl c1799trr (by decide +kernel) c1799trl_closed c1799trr_closed
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1011062605621) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 2597347297
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e09e73800038201de000ecb40038071b55000038c6d5400a80718d85a180000804f35800344400000000600ef5800018001ea000e3600000003201
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c676a6b4000060f9ad000132c80038076abe01e601c571968c8000792000e000de480004636382465e0000e08000006438201de00016380000e36a9e
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501337871234) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xb464079a32f01de79ae6b465e779ce739c0038000), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501337871234) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 3877347297
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038261ce0000e080778003b2d000e01c6d540000e31b5501ea000e36000a80718d800000000600ef580001803cd6000d1100000003201
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ad0000183c0038076abe01e601c57180038e319da01de000163800380037925a180000e080000064382000118d8e080000e36a9e
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1151990760322) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x7980ef5a1879ae6b4218761ce739c0038000), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1151990760322) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 7717347297
noncomputable def c1802tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b80039e03d56000d130f55818f44c3d56c63d130f55818c7a000000000600f1580001803d560031e80f55b18c7a0
noncomputable def c1802tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01cf17407a818fc2d01eac63f0b4000000320101eec63e78000b80739e0002ec7ce7800788003c2d
noncomputable def c1802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33153415648) c1802tll c1802tlr
noncomputable def c1802trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38078bc6000e000e2480000e78b9e0000f9e2e780004e78382000039cf1740003e73c5d00000190e08078800058e
noncomputable def c1802trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad0c6318feab4000c63faad006318fc003be73ae201eac7cd738003b1f8bd6000e39ceb8aab4000060f
noncomputable def c1802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883815886) c1802trl c1802trr
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 991902813) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf9cc739b1f300e6c63c0c7b18c031800300018000), (unpackWindows 5 3 5 0xf501e27aac0038000), c1802t⟩
theorem c1802tll_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tll.values = true := by
  decide +kernel
theorem c1802tlr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tlr.values = true := by
  decide +kernel
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33153415648) c1802tll c1802tlr (by decide +kernel) c1802tll_closed c1802tlr_closed
theorem c1802trl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802trl.values = true := by
  decide +kernel
theorem c1802trr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802trr.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883815886) c1802trl c1802trr (by decide +kernel) c1802trl_closed c1802trr_closed
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 991902813) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 8997347297
noncomputable def c1803tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f20646ba0f7581914543dd6c64515007c8003ae83dfa06322e0f7eb18c8b800000000600f3580001803dfa00322e0f758003454
noncomputable def c1803tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ad75940798003d2d000e01d7594003b235d653dd60031c84f75818c721003201d6ba000cb235ae80000000c804f75b18c721
noncomputable def c1803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33472191208) c1803tll c1803tlr
noncomputable def c1803trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1eec63bab80000ebac9e00011aeb27807b818eeae00015ae8e08079800058e01ee06475d407bb191d7500000190e080038003992
noncomputable def c1803trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eb4318c647bad0000183eeb4000c647bad0063191c0038eb5bea01ee01d575807bb2355d6000ec8eb378003c6b5bea
noncomputable def c1803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940027086) c1803trl c1803trr
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74145125) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11ad475ab23500eac6440c8b18c031800300018000), (unpackWindows 5 3 5 0xf701e67bac0038000), c1803t⟩
theorem c1803tll_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tll.values = true := by
  decide +kernel
theorem c1803tlr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tlr.values = true := by
  decide +kernel
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33472191208) c1803tll c1803tlr (by decide +kernel) c1803tll_closed c1803tlr_closed
theorem c1803trl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803trl.values = true := by
  decide +kernel
theorem c1803trr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803trr.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940027086) c1803trl c1803trr (by decide +kernel) c1803trl_closed c1803trr_closed
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74145125) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 10277347297
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd9ce0000e09fb38000382000e01cf1740000e73c5d39ce0000e0800b80739e00000000c804f55800344c00000000600f15800018001ee000e7800788003c2d
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e73ae2aad0000183eab78000db2000e01e2f1807a80735ce000e000e2480000e78b9e00000190e080004e7838201e20001638f55800c7a2
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1579876877186) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 10 3 5 0x16fd80f501e355bcf55bf67d9ce739c0038000), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1579876877186) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 15397347297
noncomputable def c1805tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x3b9620d0b76e983eb61c56ede2a21fad8715bb78a887eb61a16ede2a200078685bb78a883eb61a16ede2a200078715bb78a885b1cf80000dd211fba2a000001a10001cc80000d09216c72e00000060000000000000180038f120000006003ee8a80000068403b97e000037484
noncomputable def c1805tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x16c73e85bb775143ee99b76f157bc1fba66ddbc55ef03ee998006857bc239f3addbc56ed072fceb76f15bb41fba66001a15ef072fce800685bb4000022001a16ea88e7ce800685bb40fad860000342a00ee58b78addba616c762de2b76e987eb6180000d0a8000022ddbc56ed0
noncomputable def c1805tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 102586774835392152) c1805tlll c1805tllr
noncomputable def c1805tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x3b97e0d0b74c750000380068551956c73e0d0b74c753eb6380000d417639f740000d485572fdd0000352155fad8e00003505d000000342dcd11400000000030801001c780000c9094fba160000008015b1cfc56eddd4503b97f15bb775147ee85800000200400000de2b73445
noncomputable def c1805tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x7eea0800685e374fba82ddbc578dd72fdd378abd2335cbf740d0af48cd8e7dd378abd2334fba82001a178dd7eb63c56edd13140077315bb744c53eb63c56edd1314fad8e85bb744c50ee5fb78add31d40077285bb744c57eb63a16edd131639f740d0af48cd
noncomputable def c1805tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 102584357070785653) c1805tlrl c1805tlrr
noncomputable def c1805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16774047852885268) c1805tll c1805tlr
noncomputable def c1805trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0xfad8e000002e368e7dd000010a8b9cbf74000042a2e000000342a888780071e00000120e0000380000c784800000de2b4221e00000216e683809cbf5addbc5690d0000000061038080000eddbc5690d8e7d6800685a435cbf5a001a1690d8e7d6b76f15a4340000115b9a0e02
noncomputable def c1805trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x3b97e0d0b43ab672fd6b78abe3a496c73e0d0b43ab672fd68342be3a49cbf5a0000d8e928e7d68342be3a4a39f5ade2af8e927eb63c56e9989f9fad8e85ba6627e3eb63c56e9989f80000ede2b7726a00003800648c8f80000e0d0b7726a3eb63a16e9989fa39f5a0000d8e92
noncomputable def c1805trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 142664794799877686) c1805trll c1805trlr
noncomputable def c1805trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x77285ba662fe5b1cfc55e916ba83b97f157a45aea5b1cfa15e916ba96c73e006a45aea0ee5f801a916ba83b97e857a45aea001dcb76f15fb79fad8eddbc53ebe001dc800685fb79fad8e001a13ebe0ee5fb78ad0ead8fad8e001a13ebe3eb63b76f14faf80000eddba286e6
noncomputable def c1805trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x8e7dd378ade0b7dcbf74de2b782df8e7dd0342de0b7e39f7400000160f72fdd000000583dcbf740d0b782df8e7d68006a21c7a39f5addba2871e72fd6b76e8a1c7a39f74de2bc67068e7dd0342f19c19cbf740d0bc670672fdd378af19c19cbf5a001a8871e
noncomputable def c1805trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 131053874733822) c1805trrl c1805trrr
noncomputable def c1805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 102584357070584502) c1805trl c1805trr
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 142892728106449117) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 7 0x376f15bc56f15bb742ddb8342ddbc55e0d0af000d08000340000600000), (unpackWindows 12 3 7 0x7eb639f5b1c3b97ee5fba8e7dd000ee5cbf5b1cfad5b1cf800e3c0000e00000), c1805t⟩
theorem c1805tlll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlll.values = true := by
  decide +kernel
theorem c1805tllr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tllr.values = true := by
  decide +kernel
theorem c1805tll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 102586774835392152) c1805tlll c1805tllr (by decide +kernel) c1805tlll_closed c1805tllr_closed
theorem c1805tlrl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlrl.values = true := by
  decide +kernel
theorem c1805tlrr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlrr.values = true := by
  decide +kernel
theorem c1805tlr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 102584357070785653) c1805tlrl c1805tlrr (by decide +kernel) c1805tlrl_closed c1805tlrr_closed
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16774047852885268) c1805tll c1805tlr (by decide +kernel) c1805tll_closed c1805tlr_closed
theorem c1805trll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trll.values = true := by
  decide +kernel
theorem c1805trlr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trlr.values = true := by
  decide +kernel
theorem c1805trl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 142664794799877686) c1805trll c1805trlr (by decide +kernel) c1805trll_closed c1805trlr_closed
theorem c1805trrl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trrl.values = true := by
  decide +kernel
theorem c1805trrr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trrr.values = true := by
  decide +kernel
theorem c1805trr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 131053874733822) c1805trrl c1805trrr (by decide +kernel) c1805trrl_closed c1805trrr_closed
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 102584357070584502) c1805trl c1805trr (by decide +kernel) c1805trl_closed c1805trr_closed
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 142892728106449117) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1806M : Machine 4 := unpackMachine4 16677347297
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038269ce0000e080778003b2d000e01c6d540000e31b5501ea000e36000a80718d800000000600ef580001803cd6000d1100000003201
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ad00001a3c0038076abe01e601c57180038e319da01de000163800380037925a1a0000e080000064382000118d8e080000e36a9e
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1156285727618) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x7980ef5a1a79ae6b421a769ce739c0038000), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1156285727618) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 20517347297
noncomputable def c1807tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b80039e03d56000d130f5581af44c3d56d6bd130f5581ad7a000000000600f1580001803d560035e80f55b5ad7a0
noncomputable def c1807tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01cf17407a81afc2d01ead6bf0b4000000320101eed6be78000b80739e0002ed7ce7800788003c2d
noncomputable def c1807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33153546720) c1807tll c1807tlr
noncomputable def c1807trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38078bc6000e000e2480000e78b9e0000f9e2e780004e78382000039cf1740003e73c5d00000190e08078800058e
noncomputable def c1807trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad0d6b5afeab4000d6bfaad006b5afc003be73ae201ead7cd738003b5f8bd6000e39ceb8aab4000068f
noncomputable def c1807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883815886) c1807trl c1807trr
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996097117) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf9cc739b5f300e6d6bc0d7b5ad035a00340018000), (unpackWindows 5 3 5 0xf501e27aac0038000), c1807t⟩
theorem c1807tll_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tll.values = true := by
  decide +kernel
theorem c1807tlr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tlr.values = true := by
  decide +kernel
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33153546720) c1807tll c1807tlr (by decide +kernel) c1807tll_closed c1807tlr_closed
theorem c1807trl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trl.values = true := by
  decide +kernel
theorem c1807trr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trr.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883815886) c1807trl c1807trr (by decide +kernel) c1807trl_closed c1807trr_closed
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996097117) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 21797347297
noncomputable def c1808tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f206c6ba0f7581b14543dd6d6c515007c8003ae83dfa06b62e0f7eb5ad8b800000000600f3580001803dfa00362e0f758003454
noncomputable def c1808tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ad75940798003d2d000e01d7594003b635d653dd60035c84f7581ad721003201d6ba000cb635ae80000000c804f75b5ad721
noncomputable def c1808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33476516584) c1808tll c1808tlr
noncomputable def c1808trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1eed6bbab80000ebac9e00011aeb27807b81aeeae00015ae8e08079800058e01ee06c75d407bb5b1d7500000190e080038003992
noncomputable def c1808trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eb435ad6c7bad00001a3eeb4000d6c7bad006b5b1c0038eb5bea01ee01d575807bb6355d6000ed8eb378003c6b5bea
noncomputable def c1808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940027086) c1808trl c1808trr
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74145125) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11ad475ab63500ead6c40d8b5ad035a00340018000), (unpackWindows 5 3 5 0xf701e67bac0038000), c1808t⟩
theorem c1808tll_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tll.values = true := by
  decide +kernel
theorem c1808tlr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tlr.values = true := by
  decide +kernel
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33476516584) c1808tll c1808tlr (by decide +kernel) c1808tll_closed c1808tlr_closed
theorem c1808trl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808trl.values = true := by
  decide +kernel
theorem c1808trr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808trr.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940027086) c1808trl c1808trr (by decide +kernel) c1808trl_closed c1808trr_closed
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74145125) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 23077347297
noncomputable def c1809tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xd59003f5e2786feef881f9eefedc07e7dbfb70ad9003f5e27ac00f26cc75003c9b274c0003000000000c00d240003001d50036d007e5bbfb70
noncomputable def c1809tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x31d7dbf2ec9eb003cbd27afbbf2ecc75eefcbb27afdbf2ec00fbfbbec27adbbf2ec9e10fdbe231a43f6f8800f0dbbe431d5bbf2ec
noncomputable def c1809tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 213255122824) c1809tlll c1809tllr
noncomputable def c1809tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x3bbd63dae7003793400000c4011cd0034094001bbd63dd59eefefe2b67dbfbf8ad96efefe3565bbfbf8ad9eefefe3567dbfbf8
noncomputable def c1809tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x7c7bbdca51f1f6f729759fbbfe85ae7f6ffa1759fdbfe859eb0fd89971d43f62650070db91567aefee265c75bfb8996b9fbbfe85
noncomputable def c1809tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 230250569293) c1809tlrl c1809tlrr
noncomputable def c1809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 214010229492) c1809tll c1809tlr
noncomputable def c1809trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x7eefc56801fdbf15ad670004cb801c3415360076efc568001b90f1e000eec3c7873400090e0000c41c08002f58702007003344ab9c00132e
noncomputable def c1809trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x7c43f75be007bdce71b59fd8a1ae1f10dbd6f87c6fef5beae7ee286bb59fb8a1aec750de667a7aeff999ec75bfe667ab9fd8a1ae
noncomputable def c1809trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 170393049502) c1809trll c1809trlr
noncomputable def c1809trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x2b9c36ebded670dbaf7b1d7dde7ca1f1ee2a7587c7d8a9d69ebef79f2b1d7bde7cac7500b9f2a7adbde7cac756f79f2a7afdde7ca
noncomputable def c1809trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x2bc83f77bfd720fddeff5c836f7bfaf2bfbdeff5cafef7bfaf20002c3f5c8000b0fd67bfbaf7ab9c3f6bded670fdaf7abc836f7bf
noncomputable def c1809trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187351100382) c1809trrl c1809trrr
noncomputable def c1809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 170389596106) c1809trl c1809trr
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 520023269) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 6 0xfdbfbf6feef6ef0db003000), (unpackWindows 8 2 6 0xc751f19ebd67ae71cd007000), c1809t⟩
theorem c1809tlll_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tlll.values = true := by
  decide +kernel
theorem c1809tllr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tllr.values = true := by
  decide +kernel
theorem c1809tll_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 213255122824) c1809tlll c1809tllr (by decide +kernel) c1809tlll_closed c1809tllr_closed
theorem c1809tlrl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tlrl.values = true := by
  decide +kernel
theorem c1809tlrr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tlrr.values = true := by
  decide +kernel
theorem c1809tlr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 230250569293) c1809tlrl c1809tlrr (by decide +kernel) c1809tlrl_closed c1809tlrr_closed
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 214010229492) c1809tll c1809tlr (by decide +kernel) c1809tll_closed c1809tlr_closed
theorem c1809trll_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trll.values = true := by
  decide +kernel
theorem c1809trlr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trlr.values = true := by
  decide +kernel
theorem c1809trl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 170393049502) c1809trll c1809trlr (by decide +kernel) c1809trll_closed c1809trlr_closed
theorem c1809trrl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trrl.values = true := by
  decide +kernel
theorem c1809trrr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trrr.values = true := by
  decide +kernel
theorem c1809trr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187351100382) c1809trrl c1809trrr (by decide +kernel) c1809trrl_closed c1809trrr_closed
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 170389596106) c1809trl c1809trr (by decide +kernel) c1809trl_closed c1809trr_closed
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 520023269) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 7717347397
noncomputable def c1810tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f00ffc033f03f3c3fcf03cfc3ff303c3c3fc30000c3f030fccc3f0f0
noncomputable def c1810tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc13c337f3ccfc333fcccfff33fc0cfcc33f00cfffc0300c0f033ff0c
noncomputable def c1810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1810tll c1810tlr
noncomputable def c1810trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03e3f0f833f20c3c83cf20ffc8ffcd00cc80fcd0cf34f3cd0ff340f32
noncomputable def c1810trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30f3fc3cf00f3fff8000f3f03cf0fe3f3f83f3e3ccf80f3e3fcf8f3fe
noncomputable def c1810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1810trl c1810trr
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1810t⟩
theorem c1810tll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tll.values = true := by
  decide +kernel
theorem c1810tlr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlr.values = true := by
  decide +kernel
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1810tll c1810tlr (by decide +kernel) c1810tll_closed c1810tlr_closed
theorem c1810trl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trl.values = true := by
  decide +kernel
theorem c1810trr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trr.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1810trl c1810trr (by decide +kernel) c1810trl_closed c1810trr_closed
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 20517347397
noncomputable def c1811tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc03ff00cfc0fcf0ff3c0f3f0fc3c3ff303c3c3fc30000c3f030fccc00cf0
noncomputable def c1811tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc100f07f3cc0f333fcccfff33ff0c0c333fc0cfffc3f00cfcc33f0cc
noncomputable def c1811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1811tll c1811tlr
noncomputable def c1811trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0f8fc3e0cfc830f20f3c83ff200cc83fcd3ff34f3cd3f33433cd03f340f32
noncomputable def c1811trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33f3fcfcfc3f3fff8f03f00cfcf0fe3f3f83f3e3ccf80f3e3fcf8f3fe
noncomputable def c1811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1811trl c1811trr
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1811t⟩
theorem c1811tll_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tll.values = true := by
  decide +kernel
theorem c1811tlr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tlr.values = true := by
  decide +kernel
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1811tll c1811tlr (by decide +kernel) c1811tll_closed c1811tlr_closed
theorem c1811trl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811trl.values = true := by
  decide +kernel
theorem c1811trr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811trr.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1811trl c1811trr (by decide +kernel) c1811trl_closed c1811trr_closed
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 2597347497
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e09e73800038201de000ecb40038071b55000038c6d5400a80718d85a580000804f3580034c400000000600ef5800018001ea000e3600000003201
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c676a6b4800060f9ad200132c80038076abe01e601c571969c8000792000e000de4800046363824e5e0000e08000006438201de00016380000e36a9e
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501337871234) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xb4e4079a72f01de79ae6b4e5e779ce739c0038000), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501337871234) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 3877347497
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038261ce0000e080778003b2d000e01c6d540000e31b5501ea000e36000a80718d800000000600ef580001803cd6000d3100000003201
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ad2000183c0038076abe01e601c57180038e319da01de000163800380037925a580000e080000064382000118d8e080000e36a9e
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1289429713794) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x7980ef5a5879ae6b4a58761ce739c0038000), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1289429713794) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 8997347497
noncomputable def c1814tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x17000739e0000f7001939e001eab631934cc01eab001934cc01eab031934cc000f7000039e001ebb0318c9b801ebb6318c9b801ebb0000c9b8000000000018001e2b0000018001ebb0018c9b801eab000034cc
noncomputable def c1814tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x703273c5d0000763273c5d0000700073c5d01eab6318c725000f100003c2d0000000e73c5d01eab0000c72501eab0018c72500017632739e0000f7631939e000017032739e0000000000320101eab0318c725
noncomputable def c1814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1060908906976) c1814tll c1814tlr
noncomputable def c1814trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xf50318edae000f56318edae0000064e78b9e00007000038920000000e78b9e000f50018edae000001ce78382000009ce78382000f563193c6d000f500193c6d000f503193c6d0000000064382000f10000058e
noncomputable def c1814trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x3d5690318c64f3d5696318c64f3d5690000060f3d5690000c64f3d5690018c64f0000763278bd60000700e73ae2000f5632735ce000f5000735ce000f5032735ce0000703278bd60000764e73ae2
noncomputable def c1814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30065265606) c1814trl c1814trr
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1692875869) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x64e73632730327300e73631930319300193000736318c0318c0018c0000c0000300000), (unpackWindows 5 4 5 0xf5000f101eab0000700000), c1814t⟩
theorem c1814tll_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814tll.values = true := by
  decide +kernel
theorem c1814tlr_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814tlr.values = true := by
  decide +kernel
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1060908906976) c1814tll c1814tlr (by decide +kernel) c1814tll_closed c1814tlr_closed
theorem c1814trl_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814trl.values = true := by
  decide +kernel
theorem c1814trr_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814trr.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30065265606) c1814trl c1814trr (by decide +kernel) c1814trl_closed c1814trr_closed
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1692875869) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 10277347497
noncomputable def c1815tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ab783b3eb0aade39cfac2ab7ce73eb0aadfd9cfac2ab78003eb000000000600f158000180aade0003ac2ab78073eb0
noncomputable def c1815tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaade0ef7ac2ab7ce7deb0aadfd9f7ac2ab7807deb0aadf3ecfac2ab7f7b3eb0aade0077ac2ab78e7deb0
noncomputable def c1815tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2935492394672) c1815tllll c1815tlllr
noncomputable def c1815tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d560ecd330f55ce734cc3d57d9cd330f5580734ccaadf3ef7ac2ab7f7bdeb03d56000d330f558e734cc
noncomputable def c1815tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d560ef5330f55ce7d4cc3d57d9f5330f55807d4cc3d573ecd330f55f7b34cc3d560075330f558e7d4cc
noncomputable def c1815tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053759845580) c1815tllrl c1815tllrr
noncomputable def c1815tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2935492435632) c1815tlll c1815tllr
noncomputable def c1815tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b8fb39e0002f39ce78000bf6739e001ee0ece78000b80739e03d573ef5330f55f7bd4cc01ee000e78000b8e739e0
noncomputable def c1815tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d763ef6780f5df67d9e03d760ef6780f5d8e7d9e001efdece780f5d801d9e03d7601f6780f5dce7d9e0
noncomputable def c1815tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33235352032) c1815tlrll c1815tlrlr
noncomputable def c1815tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d57d9f70f4f558e7dc3d3d5739f70f4f55801dc3d3d77def6780000000320101e2000f0b4f55807dc3d
noncomputable def c1815tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ea0ecf1b40004e73c5d000fd9cf1740038073c5d3d563ef70f4f55cfbdc3d3d57def70f40000e73c5d
noncomputable def c1815tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053747305533) c1815tlrrl c1815tlrrr
noncomputable def c1815tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055974480352) c1815tlrl c1815tlrr
noncomputable def c1815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053759886540) c1815tll c1815tlr
noncomputable def c1815trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf55800c7a6000e000e2480000e78b9e000139e2e780004e7838201eb3ecf1b407af7b3c6d00000190e08078800058e
noncomputable def c1815trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ea0ee36b8f55cfac7a63d57deb1e98f5583ac7a63d5639b1e98f55ce6c7a63d57d9b1e98f558fac7a6
noncomputable def c1815trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053743826854) c1815trlll c1815trllr
noncomputable def c1815trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ea0ecd73807ace735ce01ebd9cd73807a80735ce01eb3ee36b807af7b8dae000e01e2f1807a8e735ce
noncomputable def c1815trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad2000d93c003f673ae2aad2000183c0038e73ae201eb3ecd73807af7b35ce000fd9e2f58003ce73ae2
noncomputable def c1815trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32899806670) c1815trlrl c1815trlrr
noncomputable def c1815trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32899829166) c1815trll c1815trlr
noncomputable def c1815trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad2007593eab4cfb364faad3decd93eab483b364faad239cd93eab4ce7364faad3d9cd93eab48fb364f
noncomputable def c1815trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad200019deab4cfbd64faad3def593eab483bd64faad239f593eab4ce7d64faad3d9f593eab48fbd64f
noncomputable def c1815trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934671136335) c1815trrll c1815trrlr
noncomputable def c1815trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad3decd9deab48fb3677aad33ecd9deab4f673677aad201cd9deab48e73677aad339cd9deab483b3677
noncomputable def c1815trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad3def59deab48fbd677aad33ef59deab4f67d677aad201f59deab48e7d677aad339f59deab483bd677
noncomputable def c1815trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934670743159) c1815trrrl c1815trrrr
noncomputable def c1815trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934670636663) c1815trrl c1815trrr
noncomputable def c1815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934671095375) c1815trl c1815trr
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32899808365) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1def67de8fbd077bd9f673e8e7d00fa0077bd9cfb31f660ecfb39ce731ce601cc0018000), (unpackWindows 5 3 5 0xf501e27aac0038000), c1815t⟩
theorem c1815tllll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tllll.values = true := by
  decide +kernel
theorem c1815tlllr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlllr.values = true := by
  decide +kernel
theorem c1815tlll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2935492394672) c1815tllll c1815tlllr (by decide +kernel) c1815tllll_closed c1815tlllr_closed
theorem c1815tllrl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tllrl.values = true := by
  decide +kernel
theorem c1815tllrr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tllrr.values = true := by
  decide +kernel
theorem c1815tllr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053759845580) c1815tllrl c1815tllrr (by decide +kernel) c1815tllrl_closed c1815tllrr_closed
theorem c1815tll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2935492435632) c1815tlll c1815tllr (by decide +kernel) c1815tlll_closed c1815tllr_closed
theorem c1815tlrll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlrll.values = true := by
  decide +kernel
theorem c1815tlrlr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlrlr.values = true := by
  decide +kernel
theorem c1815tlrl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33235352032) c1815tlrll c1815tlrlr (by decide +kernel) c1815tlrll_closed c1815tlrlr_closed
theorem c1815tlrrl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlrrl.values = true := by
  decide +kernel
theorem c1815tlrrr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlrrr.values = true := by
  decide +kernel
theorem c1815tlrr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053747305533) c1815tlrrl c1815tlrrr (by decide +kernel) c1815tlrrl_closed c1815tlrrr_closed
theorem c1815tlr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055974480352) c1815tlrl c1815tlrr (by decide +kernel) c1815tlrl_closed c1815tlrr_closed
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053759886540) c1815tll c1815tlr (by decide +kernel) c1815tll_closed c1815tlr_closed
theorem c1815trlll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trlll.values = true := by
  decide +kernel
theorem c1815trllr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trllr.values = true := by
  decide +kernel
theorem c1815trll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053743826854) c1815trlll c1815trllr (by decide +kernel) c1815trlll_closed c1815trllr_closed
theorem c1815trlrl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trlrl.values = true := by
  decide +kernel
theorem c1815trlrr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trlrr.values = true := by
  decide +kernel
theorem c1815trlr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32899806670) c1815trlrl c1815trlrr (by decide +kernel) c1815trlrl_closed c1815trlrr_closed
theorem c1815trl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32899829166) c1815trll c1815trlr (by decide +kernel) c1815trll_closed c1815trlr_closed
theorem c1815trrll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trrll.values = true := by
  decide +kernel
theorem c1815trrlr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trrlr.values = true := by
  decide +kernel
theorem c1815trrl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934671136335) c1815trrll c1815trrlr (by decide +kernel) c1815trrll_closed c1815trrlr_closed
theorem c1815trrrl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trrrl.values = true := by
  decide +kernel
theorem c1815trrrr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trrrr.values = true := by
  decide +kernel
theorem c1815trrr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934670743159) c1815trrrl c1815trrrr (by decide +kernel) c1815trrrl_closed c1815trrrr_closed
theorem c1815trr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934670636663) c1815trrl c1815trrr (by decide +kernel) c1815trrl_closed c1815trrr_closed
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934671095375) c1815trl c1815trr (by decide +kernel) c1815trl_closed c1815trr_closed
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32899808365) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 14117347497
noncomputable def c1816tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x33ac37e360d670037d2379c00df48c690df8d83d2c0003000000000c00d24000300ccb0000c0075400db40
noncomputable def c1816tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xd67fe3fe0359df8ff80de77e3fe007e7f8fb70ceb8ff8d831d400f36c1f97e3edc33dc00fd7c
noncomputable def c1816tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 213242602336) c1816tlll c1816tllr
noncomputable def c1816tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x1cd00340973dff8f3fc00000310071d7f8f3ec00f0dbbe4003e3eefb0c757e3cfb33ddf8f3fc
noncomputable def c1816tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xc758ff62771d437d89dcf70df6274003bbd63ddf300348b77f400d22d0006ef58f401c36e455
noncomputable def c1816tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 231055872557) c1816tlrl c1816tlrr
noncomputable def c1816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 238907096960) c1816tll c1816tlr
noncomputable def c1816trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2f58702df3fe382b401e3eece50000c41c0b7cdf8e0ad1f17e372947c7f8dca5d737e382b75cff8e0ad
noncomputable def c1816trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x1f18fbd6f801fbbf15a1f10dbd6f801c3415360070033448001b90f1e000eec3c7801dbbf15a
noncomputable def c1816trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30937188622) c1816trll c1816trlr
noncomputable def c1816trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xdf37d8af787c7f629d6d737d8af7b3de3827cec750d29f3b3dc34a7cec758e09f387c5f629d6
noncomputable def c1816trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xdf38ffde3f7cc37f78fd738ffde3f7f4000b0fdf3fd8af7b3dc34a7f6d730002c3f5cc37f78f
noncomputable def c1816trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 231122283486) c1816trrl c1816trrr
noncomputable def c1816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 506935750) c1816trl c1816trr
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 222772058269) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 2 6 0x8ff8fbeef6effe37e30df0db003000), (unpackWindows 9 2 6 0xdfdcf7c75df3d731f11cd007000), c1816t⟩
theorem c1816tlll_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tlll.values = true := by
  decide +kernel
theorem c1816tllr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tllr.values = true := by
  decide +kernel
theorem c1816tll_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 213242602336) c1816tlll c1816tllr (by decide +kernel) c1816tlll_closed c1816tllr_closed
theorem c1816tlrl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tlrl.values = true := by
  decide +kernel
theorem c1816tlrr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tlrr.values = true := by
  decide +kernel
theorem c1816tlr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 231055872557) c1816tlrl c1816tlrr (by decide +kernel) c1816tlrl_closed c1816tlrr_closed
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 238907096960) c1816tll c1816tlr (by decide +kernel) c1816tll_closed c1816tlr_closed
theorem c1816trll_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816trll.values = true := by
  decide +kernel
theorem c1816trlr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816trlr.values = true := by
  decide +kernel
theorem c1816trl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30937188622) c1816trll c1816trlr (by decide +kernel) c1816trll_closed c1816trlr_closed
theorem c1816trrl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816trrl.values = true := by
  decide +kernel
theorem c1816trrr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816trrr.values = true := by
  decide +kernel
theorem c1816trr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 231122283486) c1816trrl c1816trrr (by decide +kernel) c1816trrl_closed c1816trrr_closed
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 506935750) c1816trl c1816trr (by decide +kernel) c1816trl_closed c1816trr_closed
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 222772058269) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 15397347497
noncomputable def c1817tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1d93400135c95c00764d000003257001d93400005c95c64d2614d75d75ca193498404d75d72864d2610175d75ca193498575d75d72864d2610004d75ca193498400004d72864d2610000175ca19349840000013100000000000000c0001d53400000030064d2610000005ca193498400175d728
noncomputable def c1817tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1d97c04d75d7701d93510135d75dc000076c04d75d7701d93510005d75dc0764d4400135d77000765f0004d75dc001d97c00175d7701d93510000175dc000076c00000d7701d93510000135dc001d93535d75c95c00764d0135d7257001d93405d75c95c00764d5d75d7257000006c00035d770
noncomputable def c1817tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8324677436295516) c1817tlll c1817tllr
noncomputable def c1817tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1d93400135dc45000000000003100400075400000dc3500765f5d75d75dc000006d75d75d7700001db5d75d75dc193493c00000040100765f4d75d75dc000006d35d75d7700001db4d75d75dc001d97c05d75d77000001b0175d75dc000076c05d75d7701d93514d75d75dc0764d4575d75d770
noncomputable def c1817tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1c00035dc6d64d24f4d75d7297593493d75d75ca5d64d24f0135d7297593493c00135ca5d64d24f0005d7297593493c05d75ca5d64d24f000013297593493c000000a4d64d24f000000297401d93535d75dc4500764d0135d7711401d93405d75dc4500764d5d75d7711593493c00005ca5d
noncomputable def c1817tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8324677436300357) c1817tlrl c1817tlrr
noncomputable def c1817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 532784028847560560) c1817tll c1817tlr
noncomputable def c1817trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x764d2575d75dc851d93490175d77214764d2535d75dc851d93490005d77214764d2400005dc851d93490004d77214764d2404d75dc850001d95d75d771f400076405d75dc7d0001d94d75d771f400001d75d75dc6d0000074d75d771b400000175d75dc6d0001d90135d771f4764d2400004dc85
noncomputable def c1817trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x76535d771f360001d90135dc7cd800076405d771f3600764d4d75dc449801d93404d77112600764d0175dc449801d93575d77112600764d0004dc449800000000d771b1e0000005d75dc6c78000754000000d0e0000000d75dc1c0800000175d770702000007000003544801d934001771126
noncomputable def c1817trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 3213058) c1817trll c1817trlr
noncomputable def c1817trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x76575d75cd5e0001d90175d7357800076535d75cd5e0001d90005d7357800001c000371b560001d90000d7357800076404d75cd5e1d93494d75ca84f8764d2404d72a13e1d93490175ca84f8764d2400132a13e1d934900000484f8764d2400002a13e1d93490005ca84f8764d2575d72a13e
noncomputable def c1817trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x764d2575d75cf5f1d93490175d73d7c764d2535d75cf5f1d93490005d73d7c764d2400005cf5f1d93490004d73d7c764d2404d75cf5f1d93490000003d7c00001d75d75d9721d93490000003c3c00001c05d75d9720000075d75dc6d9800001c00d75d9720000074d75d765c8764d2400004cf5f
noncomputable def c1817trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2007317814118) c1817trrl c1817trrr
noncomputable def c1817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 130117602320182) c1817trl c1817trr
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 225827949) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 6 0x5d75d74d75d70175d70135d70035d70005d70004d70000d7000017000013000003000000), (unpackWindows 6 4 6 0x1d90001d500764d1d9349000007000000), c1817t⟩
theorem c1817tlll_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tlll.values = true := by
  decide +kernel
theorem c1817tllr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tllr.values = true := by
  decide +kernel
theorem c1817tll_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8324677436295516) c1817tlll c1817tllr (by decide +kernel) c1817tlll_closed c1817tllr_closed
theorem c1817tlrl_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tlrl.values = true := by
  decide +kernel
theorem c1817tlrr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tlrr.values = true := by
  decide +kernel
theorem c1817tlr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8324677436300357) c1817tlrl c1817tlrr (by decide +kernel) c1817tlrl_closed c1817tlrr_closed
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 532784028847560560) c1817tll c1817tlr (by decide +kernel) c1817tll_closed c1817tlr_closed
theorem c1817trll_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817trll.values = true := by
  decide +kernel
theorem c1817trlr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817trlr.values = true := by
  decide +kernel
theorem c1817trl_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 3213058) c1817trll c1817trlr (by decide +kernel) c1817trll_closed c1817trlr_closed
theorem c1817trrl_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817trrl.values = true := by
  decide +kernel
theorem c1817trrr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817trrr.values = true := by
  decide +kernel
theorem c1817trr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2007317814118) c1817trrl c1817trrr (by decide +kernel) c1817trrl_closed c1817trrr_closed
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 130117602320182) c1817trl c1817trr (by decide +kernel) c1817trl_closed c1817trr_closed
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 225827949) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 16677347497
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038269ce0000e080778003b2d000e01c6d540000e31b5501ea000e36000a80718d800000000600ef580001803cd6000d3100000003201
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ad20001a3c0038076abe01e601c57180038e319da01de000163800380037925a5a0000e080000064382000118d8e080000e36a9e
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1293724681090) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x7980ef5a5a79ae6b4a5a769ce739c0038000), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1293724681090) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 20517347497
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38073c5d000039cf17400b80739e00000000c8040788003c2d3d56006def0f5580034cc00000000600f1580001803d560035e9007b80039e0
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaade00037bc0038e73ae2aad20001a3eab78000db7000039e2e780038078bc6000139e0e08078800058e000e000e24807a80735ce
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 5 3 5 0xf501e27aac0038000), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1821M : Machine 4 := unpackMachine4 7717347597
noncomputable def c1821tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff00cfc0f3f0fcfc3f0f03f3c00330000c3f0303c3c3fcf0
noncomputable def c1821tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3304f0cdfcff3fffc00307ff3cfc3f3f33cfc0f0333c0fcf3fcfc
noncomputable def c1821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1821tll c1821tlr
noncomputable def c1821trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f8333e0f3c833f20ffc8033203cc83fcd3cf340fcd3ff3430f2
noncomputable def c1821trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c33c0ccf3f33cfcfe3cff8ff3e03cf83f3e3c3f8fffe
noncomputable def c1821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1821trl c1821trr
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1821t⟩
theorem c1821tll_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tll.values = true := by
  decide +kernel
theorem c1821tlr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tlr.values = true := by
  decide +kernel
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1821tll c1821tlr (by decide +kernel) c1821tll_closed c1821tlr_closed
theorem c1821trl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821trl.values = true := by
  decide +kernel
theorem c1821trr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821trr.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1821trl c1821trr (by decide +kernel) c1821trl_closed c1821trr_closed
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 20517347597
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf340fc13c337fffcfcff03ffc00307f0fc0ffc3f03c0cfc00030fc0c0f0f003fc033fc
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3cffc0fff3fff8f0fe3cff8f0ff0ccf83ff23c0f830f200cc80f320cfc80f3e
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 1701355217
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c1fffc000c133fc033f0fcfc03ff0333c3ff30303c00c30000c3f030ff0c0c3f0
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f3fcf8fc3e03cf80f030f3c803320c3c80fcd3c334fccd3ff34f03e
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 1893355217
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc10030433c10ffc3f3f033fc3fff030fc0c0f0333c3fc30000c3f030ffcc033f0
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f03c0c330f0000c0f3e3fcf80c033c0f830f20f3c8ffcd3f3340fcd00cc8fc3e
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 2021355217
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f03cf80f330c3c80fcd00cc8f03e0cf043ff000304c0f0000c3f0300cfc0f0cd
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 2085355217
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3c0f3e03ccc30f203f3403323c0f83fc10030433c10cfc00030fc0c0c0f00ffc0f0cd
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 2405355217
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc10cf07fff033fc03ff000304c3f00cfc0c0f0000c3f030333c3f3f0
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f03cf8ff3e03ccc30f20f3c8ffcd3c3340fcd00cc8f03e
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 2533355217
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff04f0cd003043ff0fffc033c1fcfc0c3f00cfc0c0f0000c3f030333c0cff0
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c03f303ccc0cf303fccf03e03cf830f23ff3403320f3c8ff3e
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 2597355217
noncomputable def c1829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ff3cbf3233cbc3e0cc8ccdf3340c100c3c30c304f32
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1829t⟩
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  decide +kernel
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 3877355217
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc3ec3c8cf2f3cbc3e
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 5285355217
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320ccb032f33403230cb0c1003400100c3c300304ccd
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f030f0c3cc3fc3e000ccf23ccbf32f3cb003
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 5349355217
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2fcc80f2cccbccd0cc8f32c3370c10337c3000c0c300304ccd
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3c0c3c30f30f3c0c303cc0cc3ef3c803ef0fbf03
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 5413355217
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f030f0c3f3cbc3e000c00f
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 5541355217
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f334f0cd03337fff0ff3c3f3f000307ff30fccc03f30ff0c00030fc0c00c300ccc3f0f0
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f33f0c330f3330c03033030cc3c33ccf8f03e3f0f830f23ff3403320f3c8ff3e
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 5605355217
noncomputable def c1835tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3bebbdc9be0efa8f726f83beaddc9be000a80726f8ec56ddef723b15ef7bdc8002b26c9be3b15c9bbdc8ec57b937723b15807bdc8ec56393772000000001803bd60000603b158003dc8ec56d937723b158f7bdc8
noncomputable def c1835tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xefeef72f593bfa3dcbd64efeb772f59000e01cbd64000364dc5501dfb937154003c9b2f597f63bdef0b5fd88f7bc2d7f62ddef0b5fd8807bc2d0000dc208040778003c2d7f6326ef0b40000e4dc55
noncomputable def c1835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1835tll c1835tlr
noncomputable def c1835trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xefeee4d8e23bfa3936388efeb64d8e27f62ddc96d9fd8c9b25b67f623dc96d9fd8ef725b601df26e3a880000e5ea9e0000d97aa78003800379200018410e08077800058e000edc21e49fd880725b6
noncomputable def c1835trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1fdb6f7b9637f6c3dee58dfdb377b9637f6c01ee58c07b364d96301edb93658dfdb49bb96301ec000e58cefeb778b473bfbbde2d1c003c9b8b3f000126e100c0038078b3f3bfa3de2d1c07b0e4d963
noncomputable def c1835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32193768182) c1835trl c1835trr
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x6f7b6ef63dee4dd807b9371bdc9bb90f72936401cb726b64d1c9adc200018000), (unpackWindows 5 3 5 0x1dfd7f6203bc0038000), c1835t⟩
theorem c1835tll_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tll.values = true := by
  decide +kernel
theorem c1835tlr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tlr.values = true := by
  decide +kernel
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1835tll c1835tlr (by decide +kernel) c1835tll_closed c1835tlr_closed
theorem c1835trl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trl.values = true := by
  decide +kernel
theorem c1835trr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trr.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32193768182) c1835trl c1835trr (by decide +kernel) c1835trl_closed c1835trr_closed
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 5669355217
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3c0c3f3cbc3ec30ff320cc8f323334030f0c00c1f334cf2
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 5733355217
noncomputable def c1837tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c1837tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c803320c3c8f3cd00304f0cd3f334ffcd
noncomputable def c1837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1837tll c1837tlr
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c0c0f0cc3cc3c33030cccc333f0c0f0300c0c33030000cfc3e3ccf8ff3e0300c3f03
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1837t⟩
theorem c1837tll_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tll.values = true := by
  decide +kernel
theorem c1837tlr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tlr.values = true := by
  decide +kernel
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1837tll c1837tlr (by decide +kernel) c1837tll_closed c1837tlr_closed
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 5925355217
noncomputable def c1838tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00cfc333f03cfc030f0000c03030fc0c330f0
noncomputable def c1838tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c1cc30433c1ccf0700c13ffc030010030430c1
noncomputable def c1838tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1838tlll c1838tllr
noncomputable def c1838tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdc033430cd3c337300dcff04ffc10c03400cd
noncomputable def c1838tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303320ff373fcd00ccb0fcd30f3433cd03f34cfcd
noncomputable def c1838tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1838tlrl c1838tlrr
noncomputable def c1838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1838tll c1838tlr
noncomputable def c1838trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e00cfb033e30cfb003e0c3cb30f2000f8f03e
noncomputable def c1838trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300ccf033330ccc003333cf83f3ecfcfb0033
noncomputable def c1838trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200510) c1838trll c1838trlr
noncomputable def c1838trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff300fcf03f303fcc00f333ccc3f33cfcccc0f3
noncomputable def c1838trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0fccc3c0f0fc3c3f030fc003cc00f00c3c330f
noncomputable def c1838trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1838trrl c1838trrr
noncomputable def c1838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c1838trl c1838trr
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1838t⟩
theorem c1838tlll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlll.values = true := by
  decide +kernel
theorem c1838tllr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tllr.values = true := by
  decide +kernel
theorem c1838tll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1838tlll c1838tllr (by decide +kernel) c1838tlll_closed c1838tllr_closed
theorem c1838tlrl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlrl.values = true := by
  decide +kernel
theorem c1838tlrr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlrr.values = true := by
  decide +kernel
theorem c1838tlr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1838tlrl c1838tlrr (by decide +kernel) c1838tlrl_closed c1838tlrr_closed
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1838tll c1838tlr (by decide +kernel) c1838tll_closed c1838tlr_closed
theorem c1838trll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trll.values = true := by
  decide +kernel
theorem c1838trlr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trlr.values = true := by
  decide +kernel
theorem c1838trl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200510) c1838trll c1838trlr (by decide +kernel) c1838trll_closed c1838trlr_closed
theorem c1838trrl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trrl.values = true := by
  decide +kernel
theorem c1838trrr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trrr.values = true := by
  decide +kernel
theorem c1838trr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1838trrl c1838trrr (by decide +kernel) c1838trrl_closed c1838trrr_closed
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c1838trl c1838trr (by decide +kernel) c1838trl_closed c1838trr_closed
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 5989355217
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c0f3f3c8c3ef0fb0f3
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 6053355217
noncomputable def c1840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c1840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0f0c3f30ff0cc0f3f0fb03330cf0f3
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1840t⟩
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tl.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tr.values = true := by
  decide +kernel
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 6245355217
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd3ff343fc10330433c13c3343ff0fffc033f0000c3f030fcfc000c1
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f333ccc3f333fccff3e03cccf03e0c3c83cf203cf8c0f3
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1841t⟩
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tl.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tr.values = true := by
  decide +kernel
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 6373355217
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30c3c8f03e000ccf0cd000c3f030003040332
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c000f00fcc33f303fcc330f
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 7717355237
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103307f3f0fffc00c0c03cc3f0f0000c3f03000cc3fcf0
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cf33e3fcf8330f0c3c83cf23cf34ffcd00cc8f03e
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 7717355257
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c83c323c337c30100307f0cd00c04fc0cff0300c0c000c3f0300f030c301
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3ff03efc3c8f03e0cc3ff3320c3c83332ff0c803323ccc8f0f2
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 7717355277
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f00cc830f23c0f800c1000c3f03003030f0cd
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 7717355337
noncomputable def c1846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc0307f0cf030f0cf333ff00033f3000c3c30f3c0c0c
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fffefcfbcfe0c3ccf23fcbfcdf334fcd0ccbc3e
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1846t⟩
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 7717355357
noncomputable def c1847tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x320100012a408072f5c2548643b563b521932f58ed4864000109520700000ed481c00000000600ed48000180cbd20000600ed5c254864
noncomputable def c1847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5e5e0001238000006438200014810e08076800048e5e5f2a424b4076da9092d01da000ec957978003b2501db2a424b5797da9092d
noncomputable def c1847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94962177) c1847tll c1847tlr
noncomputable def c1847trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ebcda907ca3b57484b349abcca907ca7af32a41f29abcda907ca5e5f09517080768ed45c2000f2a41a48003da9069201db09517097978ed45c2
noncomputable def c1847trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7af201da8fdabcd212a3f7af3484a8fdabc8076a3f7af2000df68003d212a373b5601db34b2f58076cd26af2000df680038076a37
noncomputable def c1847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501960801490) c1847trl c1847trr
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538066) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec3b5212a5212b5212a400018000), (unpackWindows 8 3 5 0x7af2d5e579780edcbd676ac0038000), c1847t⟩
theorem c1847tll_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tll.values = true := by
  decide +kernel
theorem c1847tlr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tlr.values = true := by
  decide +kernel
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94962177) c1847tll c1847tlr (by decide +kernel) c1847tll_closed c1847tlr_closed
theorem c1847trl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847trl.values = true := by
  decide +kernel
theorem c1847trr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847trr.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501960801490) c1847trl c1847trr (by decide +kernel) c1847trl_closed c1847trr_closed
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538066) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1849M : Machine 4 := unpackMachine4 7717355477
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340c1f3f3ffc3337c3c00f0c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ff3fbc3efcfbffe3fc8cf2f3c8f32f0c8332fccbff2
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 7717355537
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff3cfc0ff00fcf0f3f3c33f003c0fc3ff003c0030f0c3f30f3c0c3c
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3fcfef0fbf3efff8cf2ff34332f3340c10f04ccd3f34ff2
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 7717355557
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x304f0cdfcfc3fff0030f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cfc3e3ccf8ff3e0c3c83cf23cf34ffcd00cc8f03e
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 7717355577
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337ffcfcf3cfc0307c3c00f0c3cf3c0030f0c3f30ffc0f3c
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cffe33fbcfefffbf3ef0f8f3e3fc833203c8cf230f80fe
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 9061355217
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0d3c337fff0ff3c3f3f000307f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3ccf8ff3e0000c3cf23c0f803323cf34ffcd0c3c8fc3e
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 9125355217
noncomputable def c1854tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x196d25496d6ee349525b40040ed47498ee2000ecb40045254749000149525940000ed491d01da000ecb7715800018000000000600ed580001800000000c805bb88003b2d
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x334951ae800c8ed46ba000e000da480004a8eca200016a3b288076800058e6ee2000163a3b88ed496d065a3b525b5bb88ed496d00000190e0a3b8800058e
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454794357101) c1854tll c1854tlr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ee201db74a3b88076dd26ee36a4b74a3b8da92dd2065a01db749bb8ca92dd28ee32a4b74b71d8ed48cadc77495232b2dd8ed48ca065b2a4b748196da92dd2
noncomputable def c1854trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb7601da91f71d8076a47dc772a4a91f2ddda92a47dc776a4a91c00cda92a37000e01da8dc0005a92403dc76000e3680004a9240300332a4a8df2ddca92a47
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495432304858) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495518619850) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d876a5254b5252a480018000), (unpackWindows 9 3 5 0x6e3bcb7600663b8b771065a03b40038000), c1854t⟩
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tll.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlr.values = true := by
  decide +kernel
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454794357101) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trl.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trr.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495432304858) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495518619850) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 9189355217
noncomputable def c1855tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x768e928656e5f284a195f97ca1286501db284a195b978003a2d7e5e000e8b4087ca128650001284ac840004a1281d00003a4a0772f5800018000000000600ed580001800000000c8040768003a2d
noncomputable def c1855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b723a49f090fc8e927c2cbf32849f08edcca127c243f32849f080040e927c2000e000da48076800058e7e5e000163800000643826e5e3a4a195f978e9286500010958e080044a127c2
noncomputable def c1855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36388284517) c1855tll c1855tlr
noncomputable def c1855trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4250403cbf2000df48003ca126da7e5e01d33280878074cca6e5e01d33290fc80037d26e5f4943328076d250cca021f4943329b97c250cca01db0943328087c250cca7e5f0943329f97d250cca
noncomputable def c1855trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x43f201d24ff2fc807493fcbf349424fcedcd25093f43f349424fcedc807493fcbf309424fcedcc25093f43f309424fc0038074937000f09424dc003d250937001109424fc004525093f
noncomputable def c1855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86311939) c1855trl c1855trr
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503769069506) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d07494a12a4a109400018000), (unpackWindows 10 3 5 0x32fca1f93b72fcbdb97810f01da00200038000), c1855t⟩
theorem c1855tll_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tll.values = true := by
  decide +kernel
theorem c1855tlr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tlr.values = true := by
  decide +kernel
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36388284517) c1855tll c1855tlr (by decide +kernel) c1855tll_closed c1855tlr_closed
theorem c1855trl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trl.values = true := by
  decide +kernel
theorem c1855trr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trr.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86311939) c1855trl c1855trr (by decide +kernel) c1855trl_closed c1855trr_closed
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503769069506) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 9253355217
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36fe800038200000190e08e738000382e9ce0000e09fd3800038200003b524740778003b2d00000000600ef580001800000000c80510f000cc41
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x443c000e16c0038076a3f00103b5212c0880076f53022006637e80005a92403000e000de4a1b78000eb244360031f8a1e8000060f
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078038414) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x761da800300018000), (unpackWindows 12 3 5 0x443db7f510d811086de03bc0043fa7e9ce739c0038000), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078038414) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 9381355217
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034f0cdfcfc3fff000307ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3ccf8ff3e0000c3cf23c0f803323cf34ffcd0c3c8fc3e
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 9445355217
noncomputable def c1858tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ddf284a195f97ca1286501da000e8b5f978003a2d01db284a1740004a082010001284a0772f5800018000000000600ed580001800000000c8040000e9281d
noncomputable def c1858tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xedbca127c2bbf32849f08003ca0869201db0942e88076d250ba201da0001639f97800058e7e5e3a4a194000006438200010410e080038003692
noncomputable def c1858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887519189093) c1858tll c1858tlr
noncomputable def c1858trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2efc80037d2cbf2000df49f97d250cca6dde01d3329f978074cca6ddf0943329f97c250cca3b6e3a49f0aefc8e927c2cbf23a49f09b77d250cca
noncomputable def c1858trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2efc807493fcbf201d24fcedbd25093fbbf349424ff2fcd25093f3b6f09424feefcc25093f0001494100c003c250937000e01d24df2fcc25093f
noncomputable def c1858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69534723) c1858trl c1858trr
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503831459778) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe83a4a509525084a128200018000), (unpackWindows 8 3 5 0xcbf377e4edbbf2f6dde03b40038000), c1858t⟩
theorem c1858tll_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tll.values = true := by
  decide +kernel
theorem c1858tlr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tlr.values = true := by
  decide +kernel
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887519189093) c1858tll c1858tlr (by decide +kernel) c1858tll_closed c1858tlr_closed
theorem c1858trl_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858trl.values = true := by
  decide +kernel
theorem c1858trr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858trr.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69534723) c1858trl c1858trr (by decide +kernel) c1858trl_closed c1858trr_closed
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503831459778) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 9509355217
noncomputable def c1859tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1da3a4a195b97ca128657e5f284a194076ca128657e5e000e8b4003ca1285d3ddf284a1940768003a2d0001284a0740000e9281d0000000c80400000001803b5600006032f5800018000012848805b978003a2d
noncomputable def c1859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1ee3a49f0aefcca127c2cbf32849f0807bca127c2000f0942e88003d250ba23b732849f08003800369201da0001639f97800058e00010910e09b978e928657e5e3a4a194000006438200012820e08003ca12692
noncomputable def c1859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062885468261) c1859tll c1859tlr
noncomputable def c1859trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1094100eefc80037d2cbf2000df49b978074cca7e5f4943328f778074cca7e5e01d3328f77d250cca7e5f0943328076d250cca3ddf094332aefc8e927c2cbf23a49f08076c250cca6e5f0943329b97d250cca
noncomputable def c1859trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32fc807493f3b7201d24feefc807493fbbf349424fc07bd25093f3b7349424ff2fcd25093fbbf309424fc07bc25093f3b7309424fc003d2509370001094247c003c250937000e01d24df2fcc25093f
noncomputable def c1859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86311939) c1859trl c1859trr
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021277972418) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d07494a12a4a109400018000), (unpackWindows 10 3 5 0x32fcddf93b7203ddf97b72f3dde03b40038000), c1859t⟩
theorem c1859tll_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tll.values = true := by
  decide +kernel
theorem c1859tlr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tlr.values = true := by
  decide +kernel
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062885468261) c1859tll c1859tlr (by decide +kernel) c1859tll_closed c1859tlr_closed
theorem c1859trl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859trl.values = true := by
  decide +kernel
theorem c1859trr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859trr.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86311939) c1859trl c1859trr (by decide +kernel) c1859trl_closed c1859trr_closed
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021277972418) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 9573355217
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034f0cdfcfc3fff000307ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3ccf8ff3e0000c3cf23c0f803323cf34ffcd0c3c8fc3e
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 9701355217
noncomputable def c1861tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0fccc3ff300c3c03c30000c03030fc0c3fc30
noncomputable def c1861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c1030343ff0ff3c033f0fcfc3fff0
noncomputable def c1861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c1861tll c1861tlr
noncomputable def c1861trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c803320c3c80fcd3f33403cd3cf34ffcd
noncomputable def c1861trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0f330cc3c00333f0f8f33e3fcf80333
noncomputable def c1861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1861trl c1861trr
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1861t⟩
theorem c1861tll_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tll.values = true := by
  decide +kernel
theorem c1861tlr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tlr.values = true := by
  decide +kernel
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c1861tll c1861tlr (by decide +kernel) c1861tll_closed c1861tlr_closed
theorem c1861trl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861trl.values = true := by
  decide +kernel
theorem c1861trr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861trr.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1861trl c1861trr (by decide +kernel) c1861trl_closed c1861trr_closed
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 9765355217
noncomputable def c1862tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf0ff3c3ff300c3c3f0f00f0c3fc30000c03030fc0c3f330
noncomputable def c1862tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0430c10f30433c10c0043c01fcfc03ff0fffc000c1
noncomputable def c1862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1862tll c1862tlr
noncomputable def c1862trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf2000f8ffcd00cc830f200f34f3cd00334f0cd3f3340fcd
noncomputable def c1862trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c033303ccc330f03cf8ff3e3f0f8033e3ccf80033
noncomputable def c1862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1862trl c1862trr
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1862t⟩
theorem c1862tll_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tll.values = true := by
  decide +kernel
theorem c1862tlr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tlr.values = true := by
  decide +kernel
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1862tll c1862tlr (by decide +kernel) c1862tll_closed c1862tlr_closed
theorem c1862trl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trl.values = true := by
  decide +kernel
theorem c1862trr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trr.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1862trl c1862trr (by decide +kernel) c1862trl_closed c1862trr_closed
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 9829355217
noncomputable def c1863tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7e5f284a1940768003a2d7e5e000e8b4097ca128650000000c8040000e9281d00000000600ed58000180cbd600006000004a12b25
noncomputable def c1863tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12fc8e927c24bf32849f0b2fcca127c200123a49f09f97800058e7e5e3a4a194000006438201da00016380038003692
noncomputable def c1863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40683251813) c1863tll c1863tlr
noncomputable def c1863trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1494120d2fc80037d2cbf2000df48004ca127da7e5f49433280978074cca025f0943329f97c250cca025f4943329f978074cca
noncomputable def c1863trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fc807493f4bf349424ff2fcd25093f4bf201d24ff2fcc25093f000e01d24dc004c25093f4bf309424fc004d25093f
noncomputable def c1863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69559427) c1863trl c1863trr
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503769069506) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d07494a12a4a109400018000), (unpackWindows 8 3 5 0xcbf297e5f97812f01da00240038000), c1863t⟩
theorem c1863tll_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tll.values = true := by
  decide +kernel
theorem c1863tlr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tlr.values = true := by
  decide +kernel
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40683251813) c1863tll c1863tlr (by decide +kernel) c1863tll_closed c1863tlr_closed
theorem c1863trl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863trl.values = true := by
  decide +kernel
theorem c1863trr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863trr.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69559427) c1863trl c1863trr (by decide +kernel) c1863trl_closed c1863trr_closed
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503769069506) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 9893355217
noncomputable def c1864tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7c71c00001c0894e100031a4d00024c69c693471c70000070200001c69c100400000d85941d0000000000c0073cb00000300000000003100401cf0000d82d
noncomputable def c1864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x117d100001f320001cc69c3c48000771a70f123df4400007cc801cf00000b0e7d17c00001c0800000031070200001a7041c0800070000cf12
noncomputable def c1864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 307618442643202) c1864tll c1864tlr
noncomputable def c1864trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1cf69c69f720073c031a7dc8f7d100c69f7245f44031a7dc873df71a7116a7d17c000c45a873df31a7116a7d17cc69c45a9f45f71a7116a
noncomputable def c1864trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x25300c69c870002436164d4c02530036215b2538400034d8c000069c69c2745f45a71a7dc80000616509034e14c0000303c00070036163f
noncomputable def c1864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272478794850162) c1864trl c1864trr
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127401615102314) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1c69c31a71a71a00c6800d80d858000c0000c0000), (unpackWindows 13 3 6 0x94e17d17c73df0094d17d13df4401cf0002517c77c71c71c70001c0000), c1864t⟩
theorem c1864tll_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tll.values = true := by
  decide +kernel
theorem c1864tlr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tlr.values = true := by
  decide +kernel
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 307618442643202) c1864tll c1864tlr (by decide +kernel) c1864tll_closed c1864tlr_closed
theorem c1864trl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trl.values = true := by
  decide +kernel
theorem c1864trr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trr.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272478794850162) c1864trl c1864trr (by decide +kernel) c1864trl_closed c1864trr_closed
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127401615102314) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 10085355217
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034f0cdfcfc3fff000307ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3ccf8ff3e000cc3cf23c0f803323cf34ffcd0c3c8fc3e
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 10149355217
noncomputable def c1866tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6f62bddb76dd000000000032016f62ba4b76dd06f62bdda92dd06f62b00076dd06f62b1db76dd0000f996ed47c8000f9b6ed47c8000f9b52547c8000000000018001dab00000180000f900ed47c86f62b1da92dd0
noncomputable def c1866tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xedb6ed4975000000006438200007dda8fb6500007a4a8fb65000071da8fb65000ed96ed49753b7b100edbb2d3b7b196edbb2d000ed00003b2d00000b525491d0000000ed491d3b7b1b525bb2d3b7b1b6edbb2d
noncomputable def c1866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2750235137) c1866tll c1866tlr
noncomputable def c1866trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3b7b1b6ed45be000ed951f6ed23b7b100ed45be00007dda92ca63b7b1b52545be3b7b196ed45be00007a3ed469200007a4a92ca6000ed0000058e000009524938200000b52493820000700003692000071da92ca6
noncomputable def c1866trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x1dbd1db76a4701dbdddb76a4700007dda92a370000700076a3701dbda4b76a47000001da9248300000951f6a1f01dbddda8f8da01dbda4a8f8da01dbd1da8f8da00000a4a9248300000b51f6a1f
noncomputable def c1866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1020945985234) c1866trl c1866trr
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2108179330) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 4 5 0xb6edb96edb00edbb525bddb761db76a4b76b51f6951f600076b6ed496ed4a3ed400ed4b5254dda921da92a4a92dda8f1da8fa4a8f0000300000), (unpackWindows 5 4 5 0x1dbd3b7b1000ed0000700000), c1866t⟩
theorem c1866tll_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866tll.values = true := by
  decide +kernel
theorem c1866tlr_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866tlr.values = true := by
  decide +kernel
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2750235137) c1866tll c1866tlr (by decide +kernel) c1866tll_closed c1866tlr_closed
theorem c1866trl_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866trl.values = true := by
  decide +kernel
theorem c1866trr_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866trr.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1020945985234) c1866trl c1866trr (by decide +kernel) c1866trl_closed c1866trr_closed
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2108179330) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 10213355217
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f334f3cd03037fff000304f0cdff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c03f3000cc00f303fccfc3e3ccf83cf200cc830f23c0f8ff3e
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 10405355217
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3340ccdfffc000c103307f0f0ff3c03330000c3f0300fcc3f3f0
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cf33e3fcf803030f3c8f03e3ff3403320c3c80c3e
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 10533355217
noncomputable def c1869tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x21d5c345169f600001d745145a7d8000075c345169f6000075700345a7d80021d5c00d169f600007570d145a7d80001d5c000369f600087570000da7d81d8532c0000003000000000000000c0001cf2c0000003000000170000da7d8000075c00d169f60
noncomputable def c1869tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x7614cb45145145a000000000000c4011e14cb0d145145a1d8532c3451451681e14cb45145145a1d8532c0003451681e14cb00345145a1d8532c00000d16800875745145a7d8078532c00000d1681e14cb0000d145a1d8532c00d145168
noncomputable def c1869tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 516569760702304) c1869tlll c1869tllr
noncomputable def c1869tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1e14d145145a2d01d85345145168b407614c345145a2d21d85300345168b401e14c345145a2d21d8530d145168b487614c000345a2d00785300345168b401e14c000345a2d01d85300000368b487614c00000da2d01d8530000d168b407614c00d145a2d
noncomputable def c1869tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x69f6981c0800073c000000b0e00001d45169f6974000875145a7da5d0000000000c41c08000074345a7da5d00021d0d169f697400087400da7da5d00000000369f697400007400da7da5d0000070d169f697400001d145a7da5d
noncomputable def c1869tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 609697688594962989) c1869tlrl c1869tlrr
noncomputable def c1869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 127268470970925) c1869tll c1869tlr
noncomputable def c1869trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1d8400da7d36a0001e10d169f4da8021d8400000d36a00000745a7da8588000075169f6a1620001e100369f4da800002000da31d520000070da7da8588000001a7da61d220000070000033c4800000000da6171e00021d0000da84c8000074369f6a162
noncomputable def c1869trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1d0036985e1800087400da6178601d8530d145a2df801e14d145168b7e01d85345145a2df801e14c00d168b7e01d85300345a2df801e14c000368b7e0001e145169f4da8001d85145a7d36a01d8530000da2df801e14c345168b7e
noncomputable def c1869trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 519258419745642) c1869trll c1869trlr
noncomputable def c1869trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1e100345a613c001d8400d16984f0000070000da60fc001d8400036984f0087610000da613c000875145a617860000000da7da200c00001d145a6178600001d0d16985e18000874345a6178600001d4516985e18000001169f6981f
noncomputable def c1869trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x845a7da61dc000850000368c7f0000000da7da61dc000020369f6987700000045a7da61dc001d8514516984f00876145145a613c021d8434516984f0001e10d145a613c001d8434516984f0001e145145a613c00002000da7d46b
noncomputable def c1869trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 9526443840542799) c1869trrl c1869trrr
noncomputable def c1869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1938198763398) c1869trl c1869trr
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 609697614421560078) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 6 0x45169f0d169f00369f45a7da0da7da45145a0d145a00345a0000da4514510d14510034510000d1000003000000), (unpackWindows 12 4 6 0x87610007610001e100021d00001d21d85301d8530078530001cf000008000007000000), c1869t⟩
theorem c1869tlll_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tlll.values = true := by
  decide +kernel
theorem c1869tllr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tllr.values = true := by
  decide +kernel
theorem c1869tll_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 516569760702304) c1869tlll c1869tllr (by decide +kernel) c1869tlll_closed c1869tllr_closed
theorem c1869tlrl_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tlrl.values = true := by
  decide +kernel
theorem c1869tlrr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tlrr.values = true := by
  decide +kernel
theorem c1869tlr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 609697688594962989) c1869tlrl c1869tlrr (by decide +kernel) c1869tlrl_closed c1869tlrr_closed
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 127268470970925) c1869tll c1869tlr (by decide +kernel) c1869tll_closed c1869tlr_closed
theorem c1869trll_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869trll.values = true := by
  decide +kernel
theorem c1869trlr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869trlr.values = true := by
  decide +kernel
theorem c1869trl_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 519258419745642) c1869trll c1869trlr (by decide +kernel) c1869trll_closed c1869trlr_closed
theorem c1869trrl_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869trrl.values = true := by
  decide +kernel
theorem c1869trrr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869trrr.values = true := by
  decide +kernel
theorem c1869trr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 9526443840542799) c1869trrl c1869trrr (by decide +kernel) c1869trrl_closed c1869trrr_closed
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1938198763398) c1869trl c1869trr (by decide +kernel) c1869trl_closed c1869trr_closed
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 609697614421560078) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 10661355217
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304f0cdfcfc3f0f0ff3c3fff00fcc03330fccc00c30000c3f030ff0c3ff30
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f3fcf8fc3e3ccf803033c0f830f20f3c8ffcd3f334f3cd00cc80c3e
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 10725355217
noncomputable def c1871tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc56f7bdf63315edef7d8cc56000df63315806f7d8cc5637bdf60ed9bdf6dd03b67b7db7400098076dd000000000600ed580001803b6637db740009db76dd0
noncomputable def c1871tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6e636dbecb40000edbb4d6e6237becb5b98bdefb2d6e63b7becb40006ec820101da000ecb7315eedb7d8cc563b6df63315bedb7d80000000c805b98806fb2d
noncomputable def c1871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510560552920) c1871tll c1871tlr
noncomputable def c1871trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b72fb6e368edceedb8da0001bb52678076db76ca23b723b6e3680038003692000fbb21a4800059043820001bb6ed34000006438201da00016380000ed499e
noncomputable def c1871trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xedcbdf6a473b73b7da91c0038076a37000f6dda8dcedc8df6a476e63b7d97b9b98db765ee6e6201d97b9b988df65ee6e62f7d97b80005b76403
noncomputable def c1871tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31875484134) c1871trl c1871trr
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31875513165) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xddb6fb6c76ddb76dbecf7d86fb0076b6dfb7bdef78def00dfbb200018000), (unpackWindows 5 3 5 0x1db96e6203b40038000), c1871t⟩
theorem c1871tll_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tll.values = true := by
  decide +kernel
theorem c1871tlr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tlr.values = true := by
  decide +kernel
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510560552920) c1871tll c1871tlr (by decide +kernel) c1871tll_closed c1871tlr_closed
theorem c1871trl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871trl.values = true := by
  decide +kernel
theorem c1871trr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871trr.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31875484134) c1871trl c1871trr (by decide +kernel) c1871trl_closed c1871trr_closed
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31875513165) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 10789355217
noncomputable def c1872tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xec5637bdf63315bdef7d8cc5601bdf63b15806f7d8cc5637bdf60079bdf6dd0cc56000df600098076dd000000000600ed5800018001e637db743b1580037d8
noncomputable def c1872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190e080006ec83823f62f7becb40000edbb4d000efb6ed34f988defb2d3f6237becb4f98806fb2d0000000c8040768003b2d3f6201becb4f98bdefb2d
noncomputable def c1872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4060285433816) c1872tll c1872tlr
noncomputable def c1872trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e6201d97b8fd880765ee01f2fb6e36807ebedb8da000efb52798003db76ed201f23b6e3680000ed499e01da00016380038003692000f6ddb28807e8edb8da
noncomputable def c1872trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7cbdf6a4701faf7da91c0038076a3701f237da91c07e8df6a47000efb527d80005b764033f6237d97b8f98bdf65ee3f62f7d97b80005b76a1f
noncomputable def c1872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071743198702) c1872trl c1872trr
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116212610) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xfb6c76ddb767bec37d803b3def1bde01bc0018000), (unpackWindows 7 3 5 0x3f407c9fb13e6203b40038000), c1872t⟩
theorem c1872tll_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tll.values = true := by
  decide +kernel
theorem c1872tlr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tlr.values = true := by
  decide +kernel
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4060285433816) c1872tll c1872tlr (by decide +kernel) c1872tll_closed c1872tlr_closed
theorem c1872trl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872trl.values = true := by
  decide +kernel
theorem c1872trr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872trr.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071743198702) c1872trl c1872trr (by decide +kernel) c1872trl_closed c1872trr_closed
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116212610) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 10853355217
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfccd3c3340ccdfffc3fcf0fcfc000c1ffcc3f3300fcc3fc30000c3f0300ccc3f0f0
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f0300cff3e0000c03033f0f8f03e030f830f23ff3403320f3c8f33e
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 10981355217
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00304f0cd0ffc033f0fcfc3fff00f3c030f0fc3c03330000c3f0300fcc3fcf0
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f00cccf33e3fcf80f333c0f830f20f3c8ffcd3cf340fcd00cc80c3e
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1875M : Machine 4 := unpackMachine4 11045355217
noncomputable def c1875tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0fc3c03cf0ff3c03f30000c3f0300ccc030f0
noncomputable def c1875tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33433c10ff0430c10ffc3fff0003043cc1
noncomputable def c1875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1875tll c1875tlr
noncomputable def c1875trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f830f20f3c8ffcd00f34f3cd03f340332
noncomputable def c1875trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0f330cc3cff3e00cf8f33e03cf80333
noncomputable def c1875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c1875trl c1875trr
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1875t⟩
theorem c1875tll_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tll.values = true := by
  decide +kernel
theorem c1875tlr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tlr.values = true := by
  decide +kernel
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1875tll c1875tlr (by decide +kernel) c1875tll_closed c1875tlr_closed
theorem c1875trl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875trl.values = true := by
  decide +kernel
theorem c1875trr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875trr.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c1875trl c1875trr (by decide +kernel) c1875trl_closed c1875trr_closed
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 11109355217
noncomputable def c1876tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd03337f3f0fffc000c10fcc3f0f0000c3f0300ccc3fcf0
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cf33e3fcf803330f3c8f03e3ff3403320c3c80c3e
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1876t⟩
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tl.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 11173355217
noncomputable def c1877tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x8d32c345145a234cb451451680075d145a858234cb0000d1688d32c00d145a0025d4516a1300005c00da8580025d0036a1300000000000c0073cb0000030000974345a84c001d70d16a160
noncomputable def c1877tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x85a6070200002169e1c0800090da85a750002516a169d40000003107021e34d145168b400000da85a5d0073c000368b478d300345a2d1e34c345168b4000745a85a5d
noncomputable def c1877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50177) c1877tll c1877tlr
noncomputable def c1877trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x78d30d168b861e34d145a2e1801e345a8536a0001da85a8de878d300368b8600025168c755800076a16a3620001c00033c4800000da6171e00024368c755801e30da8536a
noncomputable def c1877trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2550d168c8700955145a321c00090da8556b0002516a155ac025500368c870001c00da60fc01e30d16984f00001a85a240c00006a16981f00001a85a789c01e34516984f
noncomputable def c1877tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31233283982) c1877trl c1877trr
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1988569860878) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x116a10da85a85a45168345a0036914510d14400d10000c0000), (unpackWindows 6 3 6 0x78c78d30073c00090001c0000), c1877t⟩
theorem c1877tll_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tll.values = true := by
  decide +kernel
theorem c1877tlr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tlr.values = true := by
  decide +kernel
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50177) c1877tll c1877tlr (by decide +kernel) c1877tll_closed c1877tlr_closed
theorem c1877trl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877trl.values = true := by
  decide +kernel
theorem c1877trr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877trr.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31233283982) c1877trl c1877trr (by decide +kernel) c1877trl_closed c1877trr_closed
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1988569860878) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 11365355217
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3340ccdfffc000c103307f0f0ff3c03330000c3f0300fcc3f3f0
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cf33e3fcf803330f3c8f03e3ff3403320c3c80c3e
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 11493355217
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cd3ff34f0cdfffc000c103337f0f0ff3c03330000c3f0300fcc3f3f0
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f033cc03f303fccf33e3fcf8f03e0c3c83cf2030f80333
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 11621355217
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd3f337fff0ff3c3f3f000307f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3fcf800030303cf03e3f0f830f23ff3403320f3c8f33e
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 11685355217
noncomputable def c1881tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x380036926e5e000163b397800058e00000190e080044a10b4100103942d04076800058ece5e000e4b4076800392d6e5e000e4b72f5800018000000000600ed580001800000000c8040044210b41
noncomputable def c1881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce7239433081568072cc2ab72394330b39cca10cc2055a3943309b9c8e50cc2ab73284330b39cc210cc2055b284330aadcc210cc20001285aa88156c210cc26e730843309b9cca10cc2
noncomputable def c1881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69298850) c1881tll c1881tlr
noncomputable def c1881trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2adc807283f002b28420dc00380728370000394207c00042104030001284100c00ac210837002b2841b6b39c80037ca002b0841b6aadc80037ca6e7201cb30b39c8072cc26e72000df2800a8e506da
noncomputable def c1881trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6e72394219f39c8e50867055a394219db9cca10867ce73284219eadc8e50867055b284219db9cc210867ce73084219c156c210867ce7201ca0fc0004210857ab73084219eadcca10867
noncomputable def c1881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1897436489791) c1881trl c1881trr
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2945408511170) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e50942108400018000), (unpackWindows 10 3 5 0x339cb739ab720057397b72f055a03b40038000), c1881t⟩
theorem c1881tll_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tll.values = true := by
  decide +kernel
theorem c1881tlr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tlr.values = true := by
  decide +kernel
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69298850) c1881tll c1881tlr (by decide +kernel) c1881tll_closed c1881tlr_closed
theorem c1881trl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881trl.values = true := by
  decide +kernel
theorem c1881trr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881trr.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1897436489791) c1881trl c1881trr (by decide +kernel) c1881trl_closed c1881trr_closed
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2945408511170) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 11749355217
noncomputable def c1882tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14bc210bc2a5ef0842f08003800369201da000163af77800058e00290842f08076800392dbdde000e4b6ef5800018000000000600ed580001800000000c8040000064382
noncomputable def c1882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x117b80037cabdee000df2a97b8072bc2bdee3942f0808b8072bc2bdee01caf080040e50bc2052e3942f0a97bca10bc200292842f0814bca10bc2bdef2842f0a97b8e50bc2
noncomputable def c1882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263036459970) c1882tll c1882tlr
noncomputable def c1882trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x117bc21085fa5ef084217c08bc21085f0011084217c00a421085f052f084217e97b807283fbdee01ca0fc00380728370000394207c0004210a2345ee01ca0fc0004210a53
noncomputable def c1882trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa5ee394217ef7b8e5085f022e394217c14b8e5085f45ee394217d17bca1085fa5ef284217c08bca1085f0011284217c00a4a1085f052f284217ef7bca1085f
noncomputable def c1882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263036459103) c1882trl c1882trr
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77661187) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e50942108400018000), (unpackWindows 11 3 5 0x17bde97ba2f7052e045c00a5eef01da00200038000), c1882t⟩
theorem c1882tll_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tll.values = true := by
  decide +kernel
theorem c1882tlr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tlr.values = true := by
  decide +kernel
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263036459970) c1882tll c1882tlr (by decide +kernel) c1882tll_closed c1882tlr_closed
theorem c1882trl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trl.values = true := by
  decide +kernel
theorem c1882trr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trr.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263036459103) c1882trl c1882trr (by decide +kernel) c1882trl_closed c1882trr_closed
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77661187) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 11813355217
noncomputable def c1883tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c1883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3e0c3c83cf23c0f8ffcd3c334fccd3cf340332
noncomputable def c1883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1883tll c1883tlr
noncomputable def c1883trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30030c0cc300f0c03033fcf800030300c0f03
noncomputable def c1883trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0033c0ccf00f3c0f0f0303c030f0cc3c3f0f
noncomputable def c1883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1883trl c1883trr
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1883t⟩
theorem c1883tll_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tll.values = true := by
  decide +kernel
theorem c1883tlr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlr.values = true := by
  decide +kernel
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1883tll c1883tlr (by decide +kernel) c1883tll_closed c1883tlr_closed
theorem c1883trl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trl.values = true := by
  decide +kernel
theorem c1883trr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trr.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1883trl c1883trr (by decide +kernel) c1883trl_closed c1883trr_closed
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 11941355217
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c334fccdfcfc3fff000307ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3fcf800030303cf03e3f0f830f23ff3403320f3c8f33e
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 12005355217
noncomputable def c1885tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38003692000f0821a48076800058e00000190e080004104382bdde0001638000420820101da000e4b6ef5800018000000000600ed580001800000000c806f77800392d
noncomputable def c1885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d6e3942f0ab7b8e50bc2adef2842f0af7bca10bc23b6a3942f0af7bc210bc23b6b2842f09b5bc210bc201db2842a88edac210bc2adef0842f09b5bca10bc2
noncomputable def c1885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31878875810) c1885tll c1885tlr
noncomputable def c1885trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe01ca0deb7b807283f0001084207c0000e5081f000f08420def7b80037ca0001084100ef7b8072bc26d6e01caf0ab7b8072bc2adee000df280004a10403
noncomputable def c1885trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xadee394217ef7b8e5085fadef284217ef7bca1085f6d6e394217ef7bc21085f3b6b284217db5bc21085f01db084215cedac21085fadef084217db5bca1085f
noncomputable def c1885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967654463) c1885trl c1885trr
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262982196162) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c87284a10842108200018000), (unpackWindows 8 3 5 0xbdef5bddb5b9db5bdde03b40038000), c1885t⟩
theorem c1885tll_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tll.values = true := by
  decide +kernel
theorem c1885tlr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tlr.values = true := by
  decide +kernel
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31878875810) c1885tll c1885tlr (by decide +kernel) c1885tll_closed c1885tlr_closed
theorem c1885trl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trl.values = true := by
  decide +kernel
theorem c1885trr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trr.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967654463) c1885trl c1885trr (by decide +kernel) c1885trl_closed c1885trr_closed
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262982196162) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 12069355217
noncomputable def c1886tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000da48003c210aa200010820e08076800058ebdde0001638076800392dbdde000e4b6ef5800018000000000600ed580001800000000c8040000064382
noncomputable def c1886tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf5b8e50bc2adee3942f0ab7bca10bc2bdef2842f0807a8e50bc2bdef0842f0807aca10bc201eb0842f08f5bc210bc2adef0842f08f5bca10bc2
noncomputable def c1886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1017186978) c1886tll c1886tlr
noncomputable def c1886trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xadee01ca0fef7b807283f0001084207c0000e5081f000e01ca0def7b80037ca0001084100ef7b8072bc23d6e01caf0ab7b8072bc2adee000df280004a10403
noncomputable def c1886trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b7b8e5085fbdee394217eb7bca1085fbdef284217cf5b8e5085fbdef084217c07aca1085f01eb084217cf5bc21085fadef084217cf5bca1085f
noncomputable def c1886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1008797783) c1886trl c1886trr
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262982196162) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e50942108400018000), (unpackWindows 8 3 5 0xbdef5bdcf5b80f5bdde03b40038000), c1886t⟩
theorem c1886tll_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tll.values = true := by
  decide +kernel
theorem c1886tlr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tlr.values = true := by
  decide +kernel
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1017186978) c1886tll c1886tlr (by decide +kernel) c1886tll_closed c1886tlr_closed
theorem c1886trl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886trl.values = true := by
  decide +kernel
theorem c1886trr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886trr.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1008797783) c1886trl c1886trr (by decide +kernel) c1886trl_closed c1886trr_closed
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262982196162) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 12133355217
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c334fccdfcfc3fff000307ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3fcf800030303cf03e3f0f830f23ff3403320f3c8f33e
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 12261355217
noncomputable def c1888tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0fccc3ff300c3c03c30000c03030fc0c3fc30
noncomputable def c1888tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400c1003343ff0ff3c033f0fcfc3fff0
noncomputable def c1888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c1888tll c1888tlr
noncomputable def c1888trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f830f20f3c8ffcd00f34f3cd03f340332
noncomputable def c1888trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0c0f0cc3c03333ccf8ff3e000cc0f33
noncomputable def c1888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1888trl c1888trr
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1888t⟩
theorem c1888tll_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tll.values = true := by
  decide +kernel
theorem c1888tlr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tlr.values = true := by
  decide +kernel
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c1888tll c1888tlr (by decide +kernel) c1888tll_closed c1888tlr_closed
theorem c1888trl_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888trl.values = true := by
  decide +kernel
theorem c1888trr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888trr.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1888trl c1888trr (by decide +kernel) c1888trl_closed c1888trr_closed
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 12325355217
noncomputable def c1889tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf0ff3c3ff300c3c3f0f00f0c3fc30000c03030fc0c3f330
noncomputable def c1889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0430c10f30433c10c0043c01fcfc03ff0fffc000c1
noncomputable def c1889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1889tll c1889tlr
noncomputable def c1889trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e3c0f803320c3c83cf23cf340fcd3c334fccd00f34ffcd
noncomputable def c1889trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c0f330303c330f3fcf8003300cf8f33e03cf80333
noncomputable def c1889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1889trl c1889trr
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1889t⟩
theorem c1889tll_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tll.values = true := by
  decide +kernel
theorem c1889tlr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tlr.values = true := by
  decide +kernel
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1889tll c1889tlr (by decide +kernel) c1889tll_closed c1889tlr_closed
theorem c1889trl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889trl.values = true := by
  decide +kernel
theorem c1889trr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889trr.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1889trl c1889trr (by decide +kernel) c1889trl_closed c1889trr_closed
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 12389355217
noncomputable def c1890tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003692026f0842f08000006438201da000163af77800058e0000000c804076800392d00000000600ed58000180bbd60000602f77800392d
noncomputable def c1890tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4dee01caf0937b8e50bc2bdee3942f0809b8072bc2bdef2842f080048e50bc2bdef0842f0809bca10bc24def2842f0809b8e50bc2
noncomputable def c1890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338891111362) c1890tll c1890tlr
noncomputable def c1890trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137b807283fbdee01ca0fc0000e5081f0001084289c003807283700132842f480004a104834dee000df2af7b80037ca00130842f480004214483
noncomputable def c1890trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdee394217ef7bca1085f026e394217d37b8e5085f0013284217c09bca1085f026f084217d37bc21085fbdef084217d37bca1085f
noncomputable def c1890tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1277233247) c1890trl c1890trr
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967655362) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e50942108400018000), (unpackWindows 8 3 5 0xbdee9bdc09bdeef01da00240038000), c1890t⟩
theorem c1890tll_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tll.values = true := by
  decide +kernel
theorem c1890tlr_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tlr.values = true := by
  decide +kernel
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338891111362) c1890tll c1890tlr (by decide +kernel) c1890tll_closed c1890tlr_closed
theorem c1890trl_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890trl.values = true := by
  decide +kernel
theorem c1890trr_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890trr.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1277233247) c1890trl c1890trr (by decide +kernel) c1890trl_closed c1890trr_closed
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967655362) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 12453355217
noncomputable def c1891tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f337fccd3c337fff000307f0cdff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1891tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033000ccf33e3fcf830333c0f830f20f3cbffcdfcf34ffcd00cc8fc3e
noncomputable def c1891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1891tll c1891tlr
noncomputable def c1891trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03ff00f0003ff3f3fffcc300ffc3ccff33ffcccf3333f0cffc33fcccffcf3
noncomputable def c1891trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cffff3ff0cf3fc3fff0fff33cf30ffcc3ffc0f0f03cfc0f0cc3c3f0f
noncomputable def c1891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c1891trl c1891trr
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1891t⟩
theorem c1891tll_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tll.values = true := by
  decide +kernel
theorem c1891tlr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tlr.values = true := by
  decide +kernel
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1891tll c1891tlr (by decide +kernel) c1891tll_closed c1891tlr_closed
theorem c1891trl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891trl.values = true := by
  decide +kernel
theorem c1891trr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891trr.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c1891trl c1891trr (by decide +kernel) c1891trl_closed c1891trr_closed
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 12645355217
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c334fccdfcfc3fff000307ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3fcf800330303cf03e3f0f830f23ff3403320f3c8f33e
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 12709355217
noncomputable def c1893tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff303ccc3f3303fcc0fc30000c0f030fc0c3fc30
noncomputable def c1893tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f334f0cd0f33400c1ff3c3f3f0fffc030cd
noncomputable def c1893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1893tll c1893tlr
noncomputable def c1893trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f8303e3c0f830f23ff340332003c83cf2
noncomputable def c1893trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c030f0cc3c0c333ccf8ff3e000cc0c0f
noncomputable def c1893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1893trl c1893trr
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1893t⟩
theorem c1893tll_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tll.values = true := by
  decide +kernel
theorem c1893tlr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tlr.values = true := by
  decide +kernel
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1893tll c1893tlr (by decide +kernel) c1893tll_closed c1893tlr_closed
theorem c1893trl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trl.values = true := by
  decide +kernel
theorem c1893trr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trr.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1893trl c1893trr (by decide +kernel) c1893trl_closed c1893trr_closed
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 12773355217
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf34ffcd3c337fff000304fccdff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c0ff3003cc03f30303cf33e3fcf8f03e0c3c83cf23f0f80033
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 14501355217
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cdfffc000c10ffc0f3f0fcfc0fff03f3c3ff303c3c00c30000c3f030ff0c033f0
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f03c0cfc3e3fcf8333f0f3c803320c3c83fcd0cf340fcd3ff34f03e
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 2) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 14693355217
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfccd00304f0cd3ffc3f3f00ffc3fff00cfc0f0f03f3c3fc30000c3f030ffcc0f3f0
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0ccfc0f3f0300cff3e0000c0f033c0f830f20f3c8ffcd03f343fcd00cc8fc3e
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 14821355217
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f03ccc333f0c3c80fcd00cc8f03e3c3343ff000304f0f0000c3f0300cfc033cd
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 14885355217
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0030433c10ff0433f0000c3f0303c3c03ff0
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0f330ccfcf03e03f3403320c3c80f3e
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 15205355217
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc13c337fff00ffc0fff00030433f03cfc0f0f0000c3f0303f3c3f3f0
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f3fcf80f330ccfc30f20f3c8ffcd03f343fcd00cc8f03e
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 15269355217
noncomputable def c1900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf34fff000304f0cd0cfc0f3f0000c3f0303c3c03ff0
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0fcf80f330ccfc0cf20ff3403320c3c8f03e
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1900t⟩
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tl.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 15333355217
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf340fcd00304fff0fffc0f0cdfcfc033f03cfc0f0f0000c3f0303f3c03ff0
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f0fcfc0ff3033cc03f30ccfcf03e3fcf830f23ff3403320f3c80f33
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 15653355217
noncomputable def c1902tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3043ff00c00400c10c3c0f0f0000c03030fc0c033f0
noncomputable def c1902tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd3c33403cd0cf3400cd0cf043fc10c03430cd
noncomputable def c1902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1902tll c1902tlr
noncomputable def c1902trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030ccf80f3e00c0cf03e00cc830f2000f8033e
noncomputable def c1902trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc00ff00ffc033f00f0c0fc3000fc333f
noncomputable def c1902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c1902trl c1902trr
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1902t⟩
theorem c1902tll_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tll.values = true := by
  decide +kernel
theorem c1902tlr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tlr.values = true := by
  decide +kernel
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1902tll c1902tlr (by decide +kernel) c1902tll_closed c1902tlr_closed
theorem c1902trl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trl.values = true := by
  decide +kernel
theorem c1902trr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trr.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c1902trl c1902trr (by decide +kernel) c1902trl_closed c1902trr_closed
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 15781355217
noncomputable def c1903tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03c3c0fcf00cfc3fc30000c3f030030c3ff30
noncomputable def c1903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc13f30433c13cf0400c10ffc0fff0fffc0f0c1
noncomputable def c1903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1903tll c1903tlr
noncomputable def c1903trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf23ff3403320c3c80fcd3c334fccd0cf343fcd
noncomputable def c1903trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03c0c333f03cfc3f3e3f0f8333e03cf8ff3e
noncomputable def c1903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1903trl c1903trr
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1903t⟩
theorem c1903tll_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tll.values = true := by
  decide +kernel
theorem c1903tlr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tlr.values = true := by
  decide +kernel
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1903tll c1903tlr (by decide +kernel) c1903tll_closed c1903tlr_closed
theorem c1903trl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903trl.values = true := by
  decide +kernel
theorem c1903trr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903trr.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1903trl c1903trr (by decide +kernel) c1903trl_closed c1903trr_closed
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 15973355217
noncomputable def c1904tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc033f03cfc3f3f0ffcc0f0f0000c3f030ff0c0fcf0
noncomputable def c1904tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd3cf043fc13ff04fcc1fffc000c13c30433c1
noncomputable def c1904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1904tll c1904tlr
noncomputable def c1904trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3e0c3c83cf23c0f8ffcd0cf340fcd0ff340332
noncomputable def c1904trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03c0c333f03cfc000303cf83f3e3fcf80c03
noncomputable def c1904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1904trl c1904trr
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1904t⟩
theorem c1904tll_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tll.values = true := by
  decide +kernel
theorem c1904tlr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tlr.values = true := by
  decide +kernel
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1904tll c1904tlr (by decide +kernel) c1904tll_closed c1904tlr_closed
theorem c1904trl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904trl.values = true := by
  decide +kernel
theorem c1904trr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904trr.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1904trl c1904trr (by decide +kernel) c1904trl_closed c1904trr_closed
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 16101355217
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334f0c10cf043fc10cfc03ff0000c3f0303c3c000c1
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03cf80f330ccfcf03e03f3403320c3c8333e
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 16165355217
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334f0c10cf043fc10cfc03ff0000c3f0303c3c000c1
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03cf80f330ccfcf03e03f3403320c3c8333e
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 16293355217
noncomputable def c1907tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00400c10ffc0fff0fffc033f03cfc0f0f0000c3f030fc3c3f3f0
noncomputable def c1907tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf34f3cdfc034f0cdfc3343fc13ff04f3c1fc30433c1fcf07ffc1
noncomputable def c1907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1907tll c1907tlr
noncomputable def c1907trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf8ff3e0ccf8f33e03cf803320c3c8ffcd03f343fcdfff34f03e
noncomputable def c1907trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3f3f3fcfcf0ff0ccfcf33f0cfcc3ff33c0fc0f3f
noncomputable def c1907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1907trl c1907trr
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1907t⟩
theorem c1907tll_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tll.values = true := by
  decide +kernel
theorem c1907tlr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tlr.values = true := by
  decide +kernel
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1907tll c1907tlr (by decide +kernel) c1907tll_closed c1907tlr_closed
theorem c1907trl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907trl.values = true := by
  decide +kernel
theorem c1907trr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907trr.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1907trl c1907trr (by decide +kernel) c1907trl_closed c1907trr_closed
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 16485355217
noncomputable def c1908tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0f3f0fcfc0fcf0000c3f0303c3c033f0
noncomputable def c1908tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0433c13cf040cc1fffc000c13c304fcc1
noncomputable def c1908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1908tll c1908tlr
noncomputable def c1908trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c803320c3c83fcd3c33433cd03f34ffcd
noncomputable def c1908trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfcff3e0ccf80f3e0fcf80f33
noncomputable def c1908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1908trl c1908trr
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1908t⟩
theorem c1908tll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tll.values = true := by
  decide +kernel
theorem c1908tlr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlr.values = true := by
  decide +kernel
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1908tll c1908tlr (by decide +kernel) c1908tll_closed c1908tlr_closed
theorem c1908trl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trl.values = true := by
  decide +kernel
theorem c1908trr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trr.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1908trl c1908trr (by decide +kernel) c1908trl_closed c1908trr_closed
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 16549355217
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff04f0cd00304f0c10cf04f3f00ffc0f0f0000c3f0300cfc0fff0
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc0f3f03cf83f3e03ccc0cf23c0f8033203f343fcd0c3c8333e
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 16613355217
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc3f3f00ffc0fcf0000c3f0303c3c033f0
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3343fc13ff0433c100304f0c13f304f3c1
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1910tll c1910tlr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e0f3c8f03e0ccf8033203f343fcd3ff3430f2
noncomputable def c1910trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfc03f33fcf80f33033cc0ff3
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trl.values = true := by
  decide +kernel
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trr.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 16677355217
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3cbc3e0cffccd0cc80c100c3c303334cf2
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 18085355217
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80c100c3c30c00700d
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff30c33f3cffc0333cbc3e300ccc3
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 18149355217
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2fcc80f2cccbccd0cc8f32c3370c10337c3000c0c300304ccd
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cfccc3f30f33f3c0c303cc0cc3ef3cb03ef0fbf03
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 18213355217
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcff03f0cff33f300ccc3f0f8003c00fcc3
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 18405355217
noncomputable def c1915tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2efb8070c4d7dee01c3135f7b8003a2dbdee000e8b40038070c4d0000000c804000430820100000000600ed58000180bdd600006000768003a2d
noncomputable def c1915tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b6f0843134003c210c4d01db0843135b77c210c4d7dee3843136f7b8e10c4d00003843135b778e10c4dbbee38431340004210c4d
noncomputable def c1915tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967647309) c1915tlll c1915tllr
noncomputable def c1915tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db0862e8af7b800058e000e000da48003c30869200018410e08076800058e7def0843136f7bc210c4d00000190e09f7b800058e
noncomputable def c1915tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdee3842f09b778e10bc2bbee3842f09f7b8e10bc2bbee01c2f09f7b8070bc27dee000ef0af7b8003bc26dde01c2f0af7b8070bc2
noncomputable def c1915tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228607462338) c1915tlrl c1915tlrr
noncomputable def c1915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228676721741) c1915tll c1915tlr
noncomputable def c1915trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3c2189b73b6f08626fc0000e1899f0001086267c00380749b73b6e3841f88edbc2107e2bbef0842f09f7bc210bc2bdef0842f080004218403
noncomputable def c1915trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db086277eefb8e189df7dee386277ef7b8e189df7dee01d277ef7b80749df7de6000e14ef798003853bbee01d277db778e189df
noncomputable def c1915trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32614922323) c1915trll c1915trlr
noncomputable def c1915trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b66384218ef7980708630026384218c0798e10863002601c218eef98070863bbef086277df7bc2189dfbdef086277df798070863
noncomputable def c1915trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbde7084218eef9c2108636de7084218df79c2108630027084218c079c2108636de6384218df798e10863bde6384218ced9c210863
noncomputable def c1915trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228085323875) c1915trrl c1915trrr
noncomputable def c1915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887573215711) c1915trl c1915trr
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887573183426) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x108621080e1000e10c200018000), (unpackWindows 8 3 5 0xbdeefbdeefb9db76dde03b40038000), c1915t⟩
theorem c1915tlll_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlll.values = true := by
  decide +kernel
theorem c1915tllr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tllr.values = true := by
  decide +kernel
theorem c1915tll_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967647309) c1915tlll c1915tllr (by decide +kernel) c1915tlll_closed c1915tllr_closed
theorem c1915tlrl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlrl.values = true := by
  decide +kernel
theorem c1915tlrr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlrr.values = true := by
  decide +kernel
theorem c1915tlr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228607462338) c1915tlrl c1915tlrr (by decide +kernel) c1915tlrl_closed c1915tlrr_closed
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228676721741) c1915tll c1915tlr (by decide +kernel) c1915tll_closed c1915tlr_closed
theorem c1915trll_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trll.values = true := by
  decide +kernel
theorem c1915trlr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trlr.values = true := by
  decide +kernel
theorem c1915trl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32614922323) c1915trll c1915trlr (by decide +kernel) c1915trll_closed c1915trlr_closed
theorem c1915trrl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trrl.values = true := by
  decide +kernel
theorem c1915trrr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trrr.values = true := by
  decide +kernel
theorem c1915trr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228085323875) c1915trrl c1915trrr (by decide +kernel) c1915trrl_closed c1915trrr_closed
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887573215711) c1915trl c1915trr (by decide +kernel) c1915trl_closed c1915trr_closed
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887573183426) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 18533355217
noncomputable def c1916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffcc3f0f8cc30cffccd0cc80c100c3c303334cf2
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1916t⟩
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  decide +kernel
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 18725355217
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccd0cc80c100c3c30f007c0d
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcf3f0fbc3333ccc3f
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 18789355217
noncomputable def c1918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffcf3f0f8cf30cffccd0cc80c100c3c303334cf2
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1918t⟩
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  decide +kernel
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 18853355217
noncomputable def c1919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3cfc3333cfc3f33cbccd0cc80c100c3c303337c3e
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1919t⟩
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  decide +kernel
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 19045355217
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320c3c83fcd0cf340fcd3ff3400c103307f3f0000c3f030fffc0f0cd
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f0ffccfff30ccfcfcf30cfcc0f333c0f8ff3e3c3ccf3f3
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 19173355217
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cccf2f0fbc333337ccd00c3c300304332
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3ff0fc33f3cfccff
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1922M : Machine 4 := unpackMachine4 20517355237
noncomputable def c1922tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7cd71d66cf1f3580034447cd63d66cf1f3e80038b000003d66cf00004759b3c7cd60001031f3580001809ad000010326b400001800000000060168400001803cd600006000000f59b1c
noncomputable def c1922tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5be6000f4b40f98071d7501e6000f4b66b400036217cd6000d8840f98003d2d5dbc01c6ba176f0003ae805bc01c6ba26bb0e3af649aec01ebd9000b0e3af6405bc000eba00000003201
noncomputable def c1922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953293668) c1922tll c1922tlr
noncomputable def c1922trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e01d66ca6b780759b25be601b3ab9f35806c7a203e601b3aba6b780039b25be60001638000006438201e6000163800b0e35679002c01d59e66bb00756799aec38d59e40038003992
noncomputable def c1922trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e38eb33e6b78e3accf001e01eb33df35c6ac7da000e01eb33e6b7807accf7cd63ab1f696f980715d600003ab1f696f980035d69ade38d66c80f980035d603e601c575800046ac7da
noncomputable def c1922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2028165554) c1922trl c1922trr
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578803600757) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x38e803d0e3500ea01c40018000), (unpackWindows 11 3 5 0x135d800b2df303e603ce6b7800f7cd735a00038000), c1922t⟩
theorem c1922tll_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tll.values = true := by
  decide +kernel
theorem c1922tlr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tlr.values = true := by
  decide +kernel
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953293668) c1922tll c1922tlr (by decide +kernel) c1922tll_closed c1922tlr_closed
theorem c1922trl_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922trl.values = true := by
  decide +kernel
theorem c1922trr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922trr.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2028165554) c1922trl c1922trr (by decide +kernel) c1922trl_closed c1922trr_closed
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578803600757) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 20517355337
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3300cc3330f0cf03030cfc3000cf3c3ff0fcc0030f0c033003c0c0c
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfef0fbf3efff8cf2ff34332f3340c10f04ccd3f34ff2
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 20517355377
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cdfffc00ccc00307fcf0000c3f030fc3c3f3f0
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3ccf8ff3e0ccfc3cf23ff3403320c3c8f03e
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 20517355437
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc1f3f3ffc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ffffbf3ef3f833f3fc833233c8fcd3337ccdff37c3e
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 20517355457
noncomputable def c1926tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c1926tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d0f07fc130340c1fff3c01fc07cc1
noncomputable def c1926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1926tll c1926tlr
noncomputable def c1926trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fc8c3e3f37fcdfc34ccdf334332
noncomputable def c1926trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ffcfbcfefff8c3f
noncomputable def c1926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1926trl c1926trr
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1926t⟩
theorem c1926tll_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tll.values = true := by
  decide +kernel
theorem c1926tlr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tlr.values = true := by
  decide +kernel
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1926tll c1926tlr (by decide +kernel) c1926tll_closed c1926tlr_closed
theorem c1926trl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926trl.values = true := by
  decide +kernel
theorem c1926trr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926trr.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1926trl c1926trr (by decide +kernel) c1926trl_closed c1926trr_closed
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 20517355477
noncomputable def c1927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3ff0f0f00f000c3c30fcc3cf0
noncomputable def c1927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340c133f3cfcfff03c1
noncomputable def c1927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1927tll c1927tlr
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe3cfbf3efff8c3e3fcbff233cbc320ccbf32f3cbc3e
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1927t⟩
theorem c1927tll_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tll.values = true := by
  decide +kernel
theorem c1927tlr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tlr.values = true := by
  decide +kernel
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1927tll c1927tlr (by decide +kernel) c1927tll_closed c1927tlr_closed
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 20517355497
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00cc830f23c0f800c1000c3f030033f0f0cd
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 20517355537
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc0ff0ffc33f3f3c03f3cfcffc3cf00fc3f3000c3c3003c3c3c
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3fbc3efcfbffe33cbfcd0ccbccd0f04ccd3f34ff2
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 20517355557
noncomputable def c1930tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf3fff0fc0f3fcf0000c3f030fc3c3f3f0
noncomputable def c1930tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400c100f07f3fcfc3f00cfcff3f3fffc
noncomputable def c1930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261948) c1930tll c1930tlr
noncomputable def c1930trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc83cf20cfc80f323cf34ffcd00cc830f2
noncomputable def c1930trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcfffe0ccfcfcfe3ccf8ff3e3c3f8f3fe
noncomputable def c1930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1930trl c1930trr
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1930t⟩
theorem c1930tll_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tll.values = true := by
  decide +kernel
theorem c1930tlr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tlr.values = true := by
  decide +kernel
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261948) c1930tll c1930tlr (by decide +kernel) c1930tll_closed c1930tlr_closed
theorem c1930trl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trl.values = true := by
  decide +kernel
theorem c1930trr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trr.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1930trl c1930trr (by decide +kernel) c1930trl_closed c1930trr_closed
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 20517355577
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33340c10f04ffc33f3cfcfff3f3cffc3c3c03c0030f0c3f30f3c00fc
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffef3f83fefffbf3e3fcbc3e33c8fcdff343320fc8cfe
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 21925355217
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400c103304f0cdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcff3e00c0c333f0f3c8f03e3ff3403320c3c8f33e
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 21989355217
noncomputable def c1933tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03f3c3fcf03cfc0f0f0000c0f030fc0c3f0f0
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf340ccd0cf3430cdfffc000c103304f0cd
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1933tll c1933tlr
noncomputable def c1933trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f83cf20c0f830f23ff340332003c80cf2
noncomputable def c1933trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfc03033ccf83f3e3fcf8033f
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1933t⟩
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tll.values = true := by
  decide +kernel
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlr.values = true := by
  decide +kernel
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trl.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trr.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 22053355217
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcd00cc80ccd03304f0cd3cf37f3f0fffc3f0f0000c3f030ff3c000c1
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f000fc033f0ccfc03030030cf33e0f3c8f03e3fcf80cc3
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 22181355217
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd03337fff0ff3c3f3f000307f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f3ccf8ff3e00c0c3cf23c0f803323cf34ffcd0c3c8fc3e
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 22245355217
noncomputable def c1936tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x331dd5ef7d8cc772abdf6331d806f7d8cc7637bdf6331dbdef7d8cc763b55f2331dbed57c800000000600ed58000180cc775955f2331d80037d8
noncomputable def c1936tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b98d5efb6d6e632abedb5b98806fb6d6e6237bedb5b98bdefb6d00003b564740768003b2d0000000c804000564820100015956474076bed5965
noncomputable def c1936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3512707250136) c1936tll c1936tlr
noncomputable def c1936trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xedcbed58ca6e632acb758076dab2ca23b735956328edc8ed58ca000e000da48003d64869200000190e08000490438201da0001638076cab2ca2
noncomputable def c1936trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xedcbdf6ac73b7357dab1c003dab2ab7000e01daadcedc8df6ac76e6357db7580004ab24036e6201db759b988df6dd66e62f7db7580005ab2403
noncomputable def c1936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1896457383382) c1936trl c1936trr
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1896457370477) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x2afb3df61bec01d9f6a8ed5acab6aca5595aaf955f57bdef78def00df59200018000), (unpackWindows 5 3 5 0x1db96e6203b40038000), c1936t⟩
theorem c1936tll_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tll.values = true := by
  decide +kernel
theorem c1936tlr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tlr.values = true := by
  decide +kernel
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3512707250136) c1936tll c1936tlr (by decide +kernel) c1936tll_closed c1936tlr_closed
theorem c1936trl_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936trl.values = true := by
  decide +kernel
theorem c1936trr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936trr.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1896457383382) c1936trl c1936trr (by decide +kernel) c1936trl_closed c1936trr_closed
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1896457370477) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 22309355217
noncomputable def c1937tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcc776abdf6331d8def7d8cc76f7bdf6331dd5ef7d83b76fb55f2331d80037d800000000600ed580001803b763b55f2331d806f7d8
noncomputable def c1937tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf98d5efb6d3e6201bedb4f988defb6d3e62f7bedb40768003b2d000159548040000ed591d0000fb56474003bed5965
noncomputable def c1937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1937tll c1937tlr
noncomputable def c1937trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db6acb758003dab2ca201f23b5632807cbed58ca01da0001638003800369200000190e080004aa438200015920e08003d655692
noncomputable def c1937trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7cbdf6ac7000e01daadc003d5f6ab701f237dab1c0005ab24033e6237db758f98bdf6dd63e6357db7580005ab2a9f
noncomputable def c1937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071729044950) c1937trl c1937trr
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31904693101) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x157d9efb0df600ecfb5476ad655b5656abeaf7bdef1bde01bc0018000), (unpackWindows 5 3 5 0xf93e6203b40038000), c1937t⟩
theorem c1937tll_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tll.values = true := by
  decide +kernel
theorem c1937tlr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tlr.values = true := by
  decide +kernel
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1937tll c1937tlr (by decide +kernel) c1937tll_closed c1937tlr_closed
theorem c1937trl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trl.values = true := by
  decide +kernel
theorem c1937trr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trr.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071729044950) c1937trl c1937trr (by decide +kernel) c1937trl_closed c1937trr_closed
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31904693101) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 22373355217
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd3f33400c1fcfc3fff03c337ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f0fcfc0c033fcf8000300c0cf03e3f0f830f23ff3403320f3c8f33e
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 22501355217
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd03337fff0fcfc03ff0003043cf0ff3c030f0000c3f030fc3c033f0
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f0fcfc03333ccf8ff3e03ccc30f20f3c8ffcd3cf340fcd00cc8f03e
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 22565355217
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33433c10ff0430c1fffc000c10f307f3f0ff3c033f0fc3c00030fc0c030f00f3c03ff0
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc0f330ccfcff3e3ccf80f3e00cccf03e0c3c83cf23ff3403cd3cf340fcd00cc8033e
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 22629355217
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3400c13c3340ccdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3fcf803330ccfcf03e00cc830f20f3c8f33e
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 22693355217
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf34ffcd0333430cd3c3343ccd00307f3f0fffc3f0f0000c3f030ff3c00cc1
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfcf03f00cfcf33f0c3ccff3e00cccf03e0c3c83cf23ccf83cf3
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 22885355217
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400c103304f0cdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcff3e00ccc333f0f3c8f03e3ff3403320c3c8f33e
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 22949355217
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cd3c3340ccd00304fff0fffc00cc13cfc0fcf0ff3c0f0f0000c3f030fc3c3f3f0
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0ccfc0f3f3fcf8f33e0fcf803333c0f80cf20f3c803320ff34ffcd0c3c8333e
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 23013355217
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cd3ff3400c13c3340ccdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc0cf300fcc0ff33ccf8ff3e0c3c83cf23c0f80333
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 23077355257
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33323cccbf0cdf0304f0cd00ccbf30c00304330c000c3f0303cc30c0c1
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f3f3fbfcfe0ccfff03e033fbf0f20c3c8f0f23c0f83cfe
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 23077355277
noncomputable def c1947tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3201003638e3972adf80038e0db7e000e383935800040c00000000600ef58000180e4d6000060000a8078e5c
noncomputable def c1947tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ad00000e0907380003825a0e0000e081b68071c7daf26000f0b77c98003c2d055a01c71f4e738000382
noncomputable def c1947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078052397) c1947tll c1947tlr
noncomputable def c1947trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15e00039e200011c5f7581568078fde06da01e3f780000f17a9e01de000163abc9800058e000e000de4b7c980035c6
noncomputable def c1947trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6f801e2f3c0038078bbf057801e2f3c00a8e38bb700011c5f7b800a8f176f200363c5dbc800d8e38bb7
noncomputable def c1947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119722678754) c1947trl c1947trr
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3800f001c40018000), (unpackWindows 16 3 5 0x6f80af000d8015df275e4c077836d055bc9ae6b42d0741ce739c0038000), c1947t⟩
theorem c1947tll_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tll.values = true := by
  decide +kernel
theorem c1947tlr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tlr.values = true := by
  decide +kernel
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078052397) c1947tll c1947tlr (by decide +kernel) c1947tll_closed c1947tlr_closed
theorem c1947trl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947trl.values = true := by
  decide +kernel
theorem c1947trr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947trr.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119722678754) c1947trl c1947trr (by decide +kernel) c1947trl_closed c1947trr_closed
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 23077355337
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337fccfc33ccc0307c0c0030c0cf3c0030f0c3f30ffc0f0c
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3f80fe33fbffe3cf8c3ef0f8cf20cc80f23fcbf3e
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 23077355397
noncomputable def c1949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc3ff0
noncomputable def c1949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8fcdff34ccdf333fcc0307ccd
noncomputable def c1949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1949tll c1949tlr
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ffff803ff0fccfefcf80fef0f8cf23fc8c3e3cfbcfe
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1949t⟩
theorem c1949tll_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tll.values = true := by
  decide +kernel
theorem c1949tlr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tlr.values = true := by
  decide +kernel
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1949tll c1949tlr (by decide +kernel) c1949tll_closed c1949tlr_closed
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 23077355437
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdfff3f3cf3f00c1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3f80fe33fbffe3cf8c3ef0f8cf20cc80f23fcbf3e
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 23077355457
noncomputable def c1951tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1951tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdff07c0dfc340c1fff3c01fc07cc1
noncomputable def c1951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1951tll c1951tlr
noncomputable def c1951trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3fc8c3ef0f80f23f37fcd0cc8cf2
noncomputable def c1951trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe03f8cfef3f8c3f
noncomputable def c1951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1951trl c1951trr
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1951t⟩
theorem c1951tll_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tll.values = true := by
  decide +kernel
theorem c1951tlr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tlr.values = true := by
  decide +kernel
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1951tll c1951tlr (by decide +kernel) c1951tll_closed c1951tlr_closed
theorem c1951trl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951trl.values = true := by
  decide +kernel
theorem c1951trr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951trr.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1951trl c1951trr (by decide +kernel) c1951trl_closed c1951trr_closed
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 23077355477
noncomputable def c1952tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1952tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8fcdff34ccdf3f3ffc0307ccd
noncomputable def c1952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1952tll c1952tlr
noncomputable def c1952trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbcf2fcc80f233c8ff2
noncomputable def c1952trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfefcf80fe33fbffe
noncomputable def c1952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1952trl c1952trr
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1952t⟩
theorem c1952tll_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tll.values = true := by
  decide +kernel
theorem c1952tlr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tlr.values = true := by
  decide +kernel
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1952tll c1952tlr (by decide +kernel) c1952tll_closed c1952tlr_closed
theorem c1952trl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952trl.values = true := by
  decide +kernel
theorem c1952trr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952trr.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1952trl c1952trr (by decide +kernel) c1952trl_closed c1952trr_closed
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 23077355537
noncomputable def c1953tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3cf000c3c30fcc03f0
noncomputable def c1953tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc03043fc03f0cfcf3f0ffc
noncomputable def c1953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1953tll c1953tlr
noncomputable def c1953trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33c8ff230f8332f334fcdff340f2
noncomputable def c1953trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfefcf80fe33fbffe
noncomputable def c1953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1953trl c1953trr
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1953t⟩
theorem c1953tll_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tll.values = true := by
  decide +kernel
theorem c1953tlr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tlr.values = true := by
  decide +kernel
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1953tll c1953tlr (by decide +kernel) c1953tll_closed c1953tlr_closed
theorem c1953trl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953trl.values = true := by
  decide +kernel
theorem c1953trr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953trr.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1953trl c1953trr (by decide +kernel) c1953trl_closed c1953trr_closed
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 23077355577
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340c1f3f3ffc3334f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3ff8cfef3fbffefcfbc3e3cf8ff203c8cf230f80fe
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 23077355597
noncomputable def c1955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbfcd0cc80f23337ccd3ff3ffc0304fcd
noncomputable def c1955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1955tll c1955tlr
noncomputable def c1955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8cfef3f83fe3cfbf3e3fc8c3ef0f80fe
noncomputable def c1955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1955trl c1955trr
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1955t⟩
theorem c1955tll_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tll.values = true := by
  decide +kernel
theorem c1955tlr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tlr.values = true := by
  decide +kernel
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1955tll c1955tlr (by decide +kernel) c1955tll_closed c1955tlr_closed
theorem c1955trl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955trl.values = true := by
  decide +kernel
theorem c1955trr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955trr.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1955trl c1955trr (by decide +kernel) c1955trl_closed c1955trr_closed
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 24485355217
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334f3cd0330400cd3c337f3f0fffc3f0f0000c3f030ff3c000c1
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f033fc030300f0c333f3c0f8f33e00cc830f20f3c8ff3e
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 24613355217
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3400c13c334f3cdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc333f0fcfc00ff3ccf8ff3e0c3c83cf23c0f803c3
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 24741355217
noncomputable def c1958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd3cf37fff0003040cc1fc3c3fcf0000c3f03003cc3f3f0
noncomputable def c1958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc03c30ccfc3f3f3c0f8f33e00cc830f20f3c8ff3e
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1958t⟩
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  decide +kernel
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 24933355217
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf34ffcd3c337fff000304fccdff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f033fc03c30300c0f030ccfcf33e3fcf8f03e0c3c83cf23f0f80003
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 25125355217
noncomputable def c1960tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c1960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f334f0cd0f3343f0d0c0343c0d0cc3430cd
noncomputable def c1960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1960tll c1960tlr
noncomputable def c1960trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf8fc3e3ccf83cf23ff3403320c3c8f03e
noncomputable def c1960trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc333f0fcfc0c3f033cc03f3000fc033f
noncomputable def c1960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1960trl c1960trr
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1960t⟩
theorem c1960tll_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tll.values = true := by
  decide +kernel
theorem c1960tlr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tlr.values = true := by
  decide +kernel
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1960tll c1960tlr (by decide +kernel) c1960tll_closed c1960tlr_closed
theorem c1960trl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trl.values = true := by
  decide +kernel
theorem c1960trr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trr.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1960trl c1960trr (by decide +kernel) c1960trl_closed c1960trr_closed
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 25253355217
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c8ffcd3c334f3cd00ccbf3f0fffc3f0f0000c3f030ff3c000c1
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff033fc3cff0cffc333f0fcfc03f33ccf8ff3e03fcc30ff
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 25573355217
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3400c13c334f3cdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc0ff30ccfc3f3f3ccf8ff3e0c3c83cf23c0f803f3
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 101371297
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f3cbc3efccb3323cc8cf2f3f70c133f7c0c00c3c300304332
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 165371297
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8cfdf3f403200040c100c3c30f0330c1
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 229371297
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f7cfd00c80c100c3c30f0330c1
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2f0fbf320ccb3323cc8cf2
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 293371297
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc3e000ccf23ccbf32f3c833233f7cfd0304030f0c3c0cc307332
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 421371297
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ec00c33233f7cfd33cbc0c0307c3000c0c3030300fd
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 485371297
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c01f004c0c00c0c30f0c3c0c
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3ef0f8cf233f7cfd0cc803e
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 549371297
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fb003f0c833233c8cfdf3f7c0c00c3c300304c32
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 741371297
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4c0c00c0c30f0c3c0c
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f0f8f32f3f4332cccbf32
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 805371297
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40c1c3040fd3033c0c00c0c30f0c0c01
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc03ec0fbc3efcc8cf20ccb3323ccbcf2
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 869371297
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40c100c3c30f0330c1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 933371297
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfdf3f40c100c3c30f0330c1
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfcf23ccbf3233cbc3e
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 1189371297
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ec0cc33233cbcf20304cfd00c3c30f033cfd
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 7717371397
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03c03320c3c8f03efc03000c1000c3f0300c030f0fd
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 20517371397
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf07fccc00307f0ccfcc3030cc0f333f00c033c3fcf0fccc00030fc0c3fc30fc3c3fc0c
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfcfc3f00cfcfcfe3ccf8f0fe3c0fcf03e0f3c833f203cc8fcfd3cff403320c3c8fc3e
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 165371497
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00c33230cbc3233c80c133f7c3c00c3c30c007cfd
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 229371497
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f7cfdc0c80c100c3c30f0f30c1
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcf2f0fbf320ccb3323cc8cf2
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 293371497
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfdf3f40c100c3c30f0f30c1
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00fcf23ccbf3233cbc3e
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 421371497
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fcfd0cc8cf2f0f00c100c3c3030f0cfd
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 485371497
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f433233c8c3df0f7c3c00c3c300304cfd
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 549371497
noncomputable def c1982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00c33233c8c3e0304cfd00c3c30f0f3cfd
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1982t⟩
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  decide +kernel
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 741371497
noncomputable def c1983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0304cfd00c3c30f0f3cfd
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1983t⟩
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  decide +kernel
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 805371497
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc330cc8cf230f80c133f7c3c00c3c30f007cfd
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 869371497
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfc320cc8cf20304cfd00c3c30f0f3cfd
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 933371497
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0304cfd00c3c30f0f3cfd
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 1125371497
noncomputable def c1987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0304cfd00c3c30f0f3cfd
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1987t⟩
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  decide +kernel
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 1189371497
noncomputable def c1988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3333cbc3e33f8cfdf3f7c3c00c3c300304332
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1988t⟩
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  decide +kernel
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 7717371597
noncomputable def c1989tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcff3fffcfc3f0333c0fcf3fcfcfffc3fcf0fcfc00330000c3f030fc3c3f03c
noncomputable def c1989tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33cf33e3fcf80ccf0f3c803320c3c8f3fd03304f0fd3fff4f03e
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1989t⟩
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tl.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tr.values = true := by
  decide +kernel
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 20517371597
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f04f0fd0fff3fffc00307f0fc0cff00ff0000c3f030fc0f3f3fc
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3fff8f0ff3cffcf03e3c3f833f203cc830f20ffc8f3fe
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 37379217
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbcfd0cc8cf20307c3d00c3c30f004cfd
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 37387217
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f833233c8cfd00c3c300307cfd
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 1317395257
noncomputable def c1993tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30700c0004cf000c3030f0c3cf0
noncomputable def c1993tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd3307cc133f43fd
noncomputable def c1993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1993tll c1993tlr
noncomputable def c1993trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fcc8332c0c8c32f0cb332
noncomputable def c1993trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cf3ef0f833eccfbf3e
noncomputable def c1993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1993trl c1993trr
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1993t⟩
theorem c1993tll_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tll.values = true := by
  decide +kernel
theorem c1993tlr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tlr.values = true := by
  decide +kernel
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1993tll c1993tlr (by decide +kernel) c1993tll_closed c1993tlr_closed
theorem c1993trl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993trl.values = true := by
  decide +kernel
theorem c1993trr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993trr.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1993trl c1993trr (by decide +kernel) c1993trl_closed c1993trr_closed
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 1317395357
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd03f4cfd3307c010307cc1c030cf0f3c0c3000c3030f0c0c01
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303cf3efcfbc0ff0f803e30f83323ff7ffd33c833e
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 1317395457
noncomputable def c1995tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3c303c3007c3000c303030c0cf0
noncomputable def c1995tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd3307cc103f4cfd
noncomputable def c1995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1995tll c1995tlr
noncomputable def c1995trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e33cbcf200f8f32fff4332cccbf32
noncomputable def c1995trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333ff3e0cfb33e3cf8c0f
noncomputable def c1995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1995trl c1995trr
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1995t⟩
theorem c1995tll_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tll.values = true := by
  decide +kernel
theorem c1995tlr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tlr.values = true := by
  decide +kernel
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1995tll c1995tlr (by decide +kernel) c1995tll_closed c1995tlr_closed
theorem c1995trl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995trl.values = true := by
  decide +kernel
theorem c1995trr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995trr.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1995trl c1995trr (by decide +kernel) c1995trl_closed c1995trr_closed
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 2597395217
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc0ff0c833233c8cfdf3f700100c3c300304c32
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 3877395217
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbcfdc0cb0c100c3c300304cfd
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0fbf320ccb3323cc8cf2
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 5221395217
noncomputable def c1998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0fb00333c8f32fccbcf20cc8cfdf3f40c100c3c30c307332
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1998t⟩
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  decide +kernel
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 5285395217
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbcfd00cb03203070c100c3c300004cfd
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc3ec00ff320ccb3323cc8cf2
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 5349395217
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f403230cb0c100c3c300304cfd
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3ec00ccf2ccc8f32fccbcf2
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 5413395217
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c003c00fcf2fcc8cf2f0fb332f3f4332c304030f0c00c133f4f32
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 5541395217
noncomputable def c2002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3e0cc8cf2c00c0fd33f7c3000c0c300307cfd
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2002t⟩
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  decide +kernel
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 5605395217
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c103f4c0100c0c30f0c3c01
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003303cc3e0cc8cf200fbc3e
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 5669395217
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0f0cc8cf2f0fbcfd30c80c100c3c3033f7c32
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 5733395217
noncomputable def c2005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300c003c00fc0333cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2005t⟩
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  decide +kernel
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 5861395217
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40c100c0c30f0c30c1
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0fb033303ccf2ccc8f32fccbcf2
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 5925395217
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0cc80fdc3f4cfd30040c100c0c30f0c30c1
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc3ec0ccc0ff3c803e3ccbf3233cb03e
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 5989395217
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfd30cb0c100c3c300304cfd
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3ec0cccf2ccc8f32fccbcf2
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 6053395217
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbcfd0ccb0c100c3c300304cfd
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0cfc3efcc8cf2f3cb033
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 6245395217
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3323ff7ffd0ff4cfdf3f73fd33040c1c304cf000c3c30f3c3cc1
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc0cff3e00cf00fccfbc3e0cf8cf23ccbf32f3c8f3e
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 6309395217
noncomputable def c2011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033f03ccf2f3cbc3e33f7cfd00c3c300304332
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2011t⟩
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  decide +kernel
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 6373395217
noncomputable def c2012tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f23c0fbc332c0cc8c3320c3c8f0fdfc3f400c1000c3f030c03040332
noncomputable def c2012tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff3f3fcc0ff330fcfc3f3c3fcff0f300fcf00f3f00cc00f33c3cf03f3
noncomputable def c2012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c2012tll c2012tlr
noncomputable def c2012trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cf30f3fc0cfc033cc0cf00f3f000ffc03ffff3cffccfff30003c00cf
noncomputable def c2012trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcff3f3c3fcfcff3c0fcfc3f3cf3cf0cf3f33cffcf3ccfcf
noncomputable def c2012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246735) c2012trl c2012trr
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2012t⟩
theorem c2012tll_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012tll.values = true := by
  decide +kernel
theorem c2012tlr_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012tlr.values = true := by
  decide +kernel
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c2012tll c2012tlr (by decide +kernel) c2012tll_closed c2012tlr_closed
theorem c2012trl_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012trl.values = true := by
  decide +kernel
theorem c2012trr_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012trr.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246735) c2012trl c2012trr (by decide +kernel) c2012trl_closed c2012trr_closed
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 7717395257
noncomputable def c2013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0f0cc8c32f0c8cf233f70010304c0c00c3c30f033cfd
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2013t⟩
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  decide +kernel
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 7717395457
noncomputable def c2014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef03ccf2f3f433230fbc010304c3c00c3c30f0f0cfd
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2014t⟩
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  decide +kernel
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 9125395217
noncomputable def c2015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0fbc030cc8c32f0c8cf233f4c3df0f700100c3c300307cfd
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2015t⟩
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  decide +kernel
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 9189395217
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f7032c304c3d00c3c300307c3d
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc3ef00ff320ccb3323cc8cf2
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 9253395217
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f0f4cfdf3f70c100c3c300304c3d
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000f003f00fcf23ccbf3233cbc3e
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2018M : Machine 4 := unpackMachine4 9445395217
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 9509395217
noncomputable def c2019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03cc3e0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2019t⟩
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  decide +kernel
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 9573395217
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc3d33f7cfd030403d00c3c300004c3d
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303fc3ef0c833233c8c03
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 9701395217
noncomputable def c2021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2021t⟩
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  decide +kernel
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 9765395217
noncomputable def c2022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f30f833233cbc3e33f4c3df0f7c0100c3c300307cfd
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2022t⟩
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  decide +kernel
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 9829395217
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03ccf2f0c8332f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 9893395217
noncomputable def c2024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2024t⟩
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  decide +kernel
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 10085395217
noncomputable def c2025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2025t⟩
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  decide +kernel
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 10277395217
noncomputable def c2026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf230fbc3e33f7cfd00c3c300304332
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2026t⟩
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  decide +kernel
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 11621395217
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0f8003003fcfd0cc80c100c3c3033f4cf2
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 11685395217
noncomputable def c2028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc3e0cc8cf2000cc32f3f40320304030f0c000133f7c32
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2028t⟩
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  decide +kernel
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 11749395217
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0f833233c800330cbcfd00c80c100c3c3033f7c32
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 11813395217
noncomputable def c2030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0f8003003fcfd0cc80c100c3c3033f4cf2
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2030t⟩
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  decide +kernel
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 11941395217
noncomputable def c2031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0f8003003fcfd0cc80c100c3c3033f4cf2
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2031t⟩
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  decide +kernel
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 12005395217
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc3e0cc8cf2000cc32f3f40320304030f0c000133f7c32
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 12069395217
noncomputable def c2033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0f833233c800330cbcfd00c80c100c3c3033f7c32
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2033t⟩
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  decide +kernel
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 12133395217
noncomputable def c2034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0f8003003fcfd0cc80c100c3c3033f4cf2
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2034t⟩
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  decide +kernel
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 12261395217
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cccf2f0f800ff3f40fd33f7c3000c0c300304332
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 12325395217
noncomputable def c2036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc3e33c803e00cfcfd03f4cfd300403030c3c300304332
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2036t⟩
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  decide +kernel
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 12389395217
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cccf2f0f800ff0cbcfd30c80c100c3c3033f4332
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 12453395217
noncomputable def c2038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cc03330cc00f33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2038t⟩
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  decide +kernel
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 12645395217
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0f8033003fcfd0cc80c100c3c3033f4cf2
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 12709395217
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00ccc3ef0f800f03cbcfd0cc80c100c3c3033f4cf2
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 12773395217
noncomputable def c2041t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00f0c03cf00f03fcc00f300fcc000f3c0f803320c3c800c1000c3f0303c3f40033
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2041t⟩
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041t.values = true := by
  decide +kernel
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 14117395217
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cc8cf2f0f8cfd00c3c300307cfd
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 15397395217
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0fc33233c8c3e0304cfd00c3c30f007cfd
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 16677395217
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33233cbc3e33f7cfd00c3c300307c32
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 18021395217
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff4cc1f304cfd33c3cf000c3030f0c00c1
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fff3ef00fc3ff0f833efff433233c8f3e
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 18085395217
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0fccf2f0c8332f0f8cfdf3f700100c3c300304c32
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 18149395217
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f703230cb0c100c3c300304cfd
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3ef00ccf2ccc8f32fccbcf2
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 18213395217
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbcfd0ccb0c100c3c300304cfd
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff003f00fc3efcc8cf2f3c8003
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 18405395217
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc3f0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 18469395217
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0fccf230fbc3e33f7cfd00c3c300304332
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 18533395217
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccf2f0fbc0333f7cfd00c3c300304332
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 18661395217
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f0fbc3333f7cfd00c3c300304332
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 18725395217
noncomputable def c2053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f33c8c3ef0f8cfdf3f7c0100c3c300304332
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2053t⟩
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  decide +kernel
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 18789395217
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fc33233cbc3e33f7cfd00c3c300307c32
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 18853395217
noncomputable def c2055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f0fbc3333f7cfd00c3c300304332
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2055t⟩
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  decide +kernel
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 19045395217
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f0fbc3333f7cfd00c3c300304332
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 19173395217
noncomputable def c2057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc33f0ffcfd0cc80c100c3c3033f4cf2
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2057t⟩
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  decide +kernel
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 20517395297
noncomputable def c2058tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de0cae150077e72b854000f9cae130003832b84c00019cae130077800b854000f9ce5b0007783396c000019ce5b0007780196c000000000600ef48000180000e0ce5b00077e7396c0
noncomputable def c2058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3832d9bd000f9cb66f4077832daa500019cb66740778003aa501df9cb6a94ef4e739b640000000c804ef48019b643bd20ce5b60ef4e7396d83bd20ce6d90000672d201
noncomputable def c2058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027705247448) c2058tll c2058tlr
noncomputable def c2058trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3be00ce72bc0086739caf00200ce72bc0780019caf3be000672bc0780339caf3bea000163c07783394b601df9ce52d8003800379200019690e08077800048e000f9cb5e48ef80000caf
noncomputable def c2058trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e9b0339ce77a6d9ce739de9b0000ce701e79ce56dcefae7395b77a6c006739c07983395b73bea0ce56dcefa80195b73be19ce72bc07980195b700260ce56dc009e7395b7
noncomputable def c2058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32320494767) c2058trl c2058trr
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x339c833900339cb40018000), (unpackWindows 4 3 5 0x1de77a40038000), c2058t⟩
theorem c2058tll_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tll.values = true := by
  decide +kernel
theorem c2058tlr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tlr.values = true := by
  decide +kernel
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027705247448) c2058tll c2058tlr (by decide +kernel) c2058tll_closed c2058tlr_closed
theorem c2058trl_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058trl.values = true := by
  decide +kernel
theorem c2058trr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058trr.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32320494767) c2058trl c2058trr (by decide +kernel) c2058trl_closed c2058trr_closed
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 20517395497
noncomputable def c2059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0ffcfd0cc8cf2f3f00c100c3c3033f0cfd
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2059t⟩
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  decide +kernel
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 21797395217
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cc8cf2f0f8cfd00c3c300307cfd
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 23077395257
noncomputable def c2061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfe33cbc320ccbc3ef3f40c133f7c0c00c3c30c004c32
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2061t⟩
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  decide +kernel
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 23077395457
noncomputable def c2062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0f8cf230f8cfef3f40c133f7c3c00c3c30f004332
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2062t⟩
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  decide +kernel
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 24485395217
noncomputable def c2063tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c80ffd00cc8f0fd000c3f0300030403fd
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffcf0ff03f0ff03f0c3fc03ff
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2063t⟩
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tl.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 24613395217
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff03ffcf0ff03f0ff03f00ffc03320c3c800c1000c3f0303c3f4f03e
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 24741395217
noncomputable def c2065tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3320c3c80cc13c3f4fffdfcfc3fff0000c3f03003cc000c1
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc0fcf0ff3c0f8ff3e03f0c33ff
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2065t⟩
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tl.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 24933395217
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc3e0f3c8f03e00cc8fcfd3fff430f200307f3f0fffc3fc30000c3f030ffcc0f0fd
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffcfcff0cffc0fffffcfff03fff0fc0f030000c0c0303f0cf0ff
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 25125395217
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c83ffd00cc8f0fd000c3f0300030433fd
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffc0fff0fffc33ff03fcff03f3c3fcf3ff
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 25253395217
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffcf0ff03fcff03f0cffc03320c3c800c1000c3f0303c3f4f03e
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 25573395217
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff03fcff03f3c3fc03320c3c800c1000c3f0303c3f4f03e
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 2597411297
noncomputable def c2070tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x74df249851380006e126144e0001b009851381d37c026144e0001b249851384cb50024984c132d4249261300000000000c0074cb0000030000002145d0c0132d484926130
noncomputable def c2070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x7616009849451d85892612514000045d0c4011d8580000243401d30000dd2d007609849856074cb261454740001c00dd613000078517584c007600009856000000000c401
noncomputable def c2070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128503351103800) c2070tll c2070tlr
noncomputable def c2070trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xb50c261249850000000c41c08b50c009249852d43092492614b50c8492498500000985175b401d326145d7d1d32c92613944000700984e610001e12613984b50c00024985
noncomputable def c2070trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d80000d67700760985159dd32d400984c474cb509261311d32d484984c470001d17434c48000026139b1e0074c00002c3801d385174b0e0001c00034c4801d326139f2e
noncomputable def c2070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1949370114) c2070trl c2070trr
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 129839085930821) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x212612498402618517498512612612492492402490002517430000c0000), (unpackWindows 6 3 6 0x76132d40074c74cb0001c0000), c2070t⟩
theorem c2070tll_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tll.values = true := by
  decide +kernel
theorem c2070tlr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tlr.values = true := by
  decide +kernel
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128503351103800) c2070tll c2070tlr (by decide +kernel) c2070tll_closed c2070tlr_closed
theorem c2070trl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trl.values = true := by
  decide +kernel
theorem c2070trr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trr.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1949370114) c2070trl c2070trr (by decide +kernel) c2070trl_closed c2070trr_closed
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 129839085930821) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 3877411297
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6fafde53da8000f6940038f7d6590000fd8c804f14efaf96c0000000c8040788003da501ec01efb4000c8f7d7b0000e01eed12d44800018000000000600f1480001800001d7ec6024a4800396c
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7b0003a6f5264000143e2990f7d53f0001beb32780038003892000efd8e249325007b4f63da800012380006c6438201e20001239325000038251ce0000e0a4a3800038200000190e08078f5fb48e
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 993076970370) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3df7afd807bdf5efd8c0018000), (unpackWindows 13 3 5 0xf63da914c949900f14c9478a64a4c94751ce739c0038000), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 993076970370) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 7717411297
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32010000db8c804ef48e4d85c000e01c9b40003a9b26d03bd2d936170003a9b9a3c3bd23929b0000049b718000000000600ef48000180000e01e68f0ef4b64a6c0
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7a000396701e9253659de980072537000e000de48003b6e37927a60a6c94dc0005c6438201de0001238077c94dca50000d936e740778003ca500000190e08077c9b748e
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14998429) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x126dd4d900726c9a39364a6b64a1c94db8c0018000), (unpackWindows 4 3 5 0x1de77a40038000), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14998429) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 8997411297
noncomputable def c2073tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01eed1000c80747b00032a7d1ec0f1e8e8a7b000000000600f148000180000147ec600f1ebe8a7b0
noncomputable def c2073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01d1964f148e8a6493c52fa299240003f632013c523a3e5b0f14be8f96c0000000c8040788003da5
noncomputable def c2073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 983546692) c2073tll c2073tlr
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1ed453e9be29929f453f01ec000e9bc078d14cea600003a332780003e8cc9e8a6401d14fc003800389201e20001238078d1fb48e00000190e080000e8fde50000fa3f794078d14fdf50001b190e08003bf63892
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 983516761) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x147ed4fa00747d1e3a3e8a7be8a1d14fd8c0018000), (unpackWindows 4 3 5 0x1e278a40038000), c2073t⟩
theorem c2073tll_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tll.values = true := by
  decide +kernel
theorem c2073tlr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tlr.values = true := by
  decide +kernel
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 983546692) c2073tll c2073tlr (by decide +kernel) c2073tll_closed c2073tlr_closed
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 983516761) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 10277411297
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33fc3e033ccf23ccbf32f3cbcfd0304cfd3f30030f0c03ccff30332
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2076M : Machine 4 := unpackMachine4 16677411297
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1c304cfdcf30fcc00c3c300f33fcc
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30fbc3e03fccf2ccc8f32fccbcf2
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 20517411297
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32010000db8c804ef48e6d85c000e01cdb40003adb36d03bd2d9b6170003adb9a3c3bd239adb000004db718000000000600ef48000180000e01e68f0ef4b66b6c0
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7a00039e701e935b679de9800735b7000e000de48003b6e37927a60b6cd6dc0005c6438201de0001238077cd6dca50000d9b6e740778003ca500000190e08077cdb748e
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15129501) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136dd6d980736cda39b66b6b66b1cd6db8c0018000), (unpackWindows 4 3 5 0x1de77a40038000), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15129501) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 21797411297
noncomputable def c2078tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01eed1000c80757b00032b7d5ec0f1e8eab7b000000000600f148000180000157ec600f1ebeab7b0
noncomputable def c2078tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01d5964f148eab6493c52faad9240003f632013c523abe5b0f14beaf96c0000000c8040788003da5
noncomputable def c2078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 987740996) c2078tll c2078tlr
noncomputable def c2078tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1ed55bebbe2992df55bf01ec000ebbc078d56cea600003ab32780003eacc9e8a6401d56fc003800389201e20001238078d5fb48e00000190e080000eafde50000fabf794078d56fdf50001b190e08003bf63892
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 987715161) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x157ed6fa80757d5e3abeab7beab1d56fd8c0018000), (unpackWindows 4 3 5 0x1e278a40038000), c2078t⟩
theorem c2078tll_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tll.values = true := by
  decide +kernel
theorem c2078tlr_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tlr.values = true := by
  decide +kernel
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 987740996) c2078tll c2078tlr (by decide +kernel) c2078tll_closed c2078tlr_closed
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tr.values = true := by
  decide +kernel
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 987715161) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 2597411397
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc8f032fc0c8f0fd30f07c3c1fc3f400c1fcf33c0010cf300030fc0c3f00c3cf3003c1
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc3c3f0f3fc3ff00ffc3f8f00f03c3cf03e3cfcbf3f20c3c83f323fccbff320cfc8f0fe
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 3877411397
noncomputable def c2080tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c13cf33f3cc0030433cc000c3f0303c03333cc
noncomputable def c2080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33200ccb033230cc8f032fc3f4c032cc0cbf032
noncomputable def c2080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2080tll c2080tlr
noncomputable def c2080trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c0f830fecc3f8c3f2cc3c803f2c0fcbc3f2
noncomputable def c2080trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3f3f0f3fc3fcf0f03c3f0f0f33c3c3f0f
noncomputable def c2080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c2080trl c2080trr
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2080t⟩
theorem c2080tll_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tll.values = true := by
  decide +kernel
theorem c2080tlr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tlr.values = true := by
  decide +kernel
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2080tll c2080tlr (by decide +kernel) c2080tll_closed c2080tlr_closed
theorem c2080trl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trl.values = true := by
  decide +kernel
theorem c2080trr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trr.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c2080trl c2080trr (by decide +kernel) c2080trl_closed c2080trr_closed
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 7717411397
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307fff00cf303fccff0c3ff30000c3f030030c3f3f0
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3c0f8fc3e3fcf830f23f3f4fffd00cc83cf2
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 10277411397
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x190e0807f811dcd501fe84773540000003201fb6284211d0003a3b997c01de000f2b7ed880084743fea0423ba0ffaa108ee8000e01e64f000000001803bd60000603ed8800040c3fea0023ba3ed88108474
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3fda842351cff68008d473fda042351c0000f32b1f3fda0476398ff6a11d8e60001dccac7c003f732fda01fe8ee5b280038f32fda01fe846aad8077800058e000e000de4807f811aab601fe01e5b28ff680038e6
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107307906) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x847408ea3b900f3dcc87992108021000200018000), (unpackWindows 5 3 5 0xff01de7fb40038000), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107307906) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 14117411397
noncomputable def c2083tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f07ffcc00307f3ccfc33033cc0ff33fff003fc03ff00cfc00030fc0c3f0f0fcfc3f00c
noncomputable def c2083tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfcf33f03cfcfffe3c3f8f3fe3c0fc3ff20c3c833f200cc8f3fd03ff4fffd03cc8f03e
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2083t⟩
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tl.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tr.values = true := by
  decide +kernel
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 15397411397
noncomputable def c2084tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3303ff0fffc3f00c0cfc3f3f0000c3f030fc3c00ff0
noncomputable def c2084tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0433c1fcf040fc1fc00400c1fcf303fccfff33f0c1
noncomputable def c2084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c2084tll c2084tlr
noncomputable def c2084trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f830f20cfc83ff23fff403323c3f4f3fd03ff40f32
noncomputable def c2084trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f3c0fcf33f03cfcf3fe03cf8ff3e3c3f8fffe
noncomputable def c2084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c2084trl c2084trr
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262081) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2084t⟩
theorem c2084tll_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tll.values = true := by
  decide +kernel
theorem c2084tlr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tlr.values = true := by
  decide +kernel
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c2084tll c2084tlr (by decide +kernel) c2084tll_closed c2084tlr_closed
theorem c2084trl_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084trl.values = true := by
  decide +kernel
theorem c2084trr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084trr.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c2084trl c2084trr (by decide +kernel) c2084trl_closed c2084trr_closed
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262081) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 16677411397
noncomputable def c2085tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc830f23c3f7f0fdfc0c8f3ccfcf33f00c000c3f0300cf3000c1
noncomputable def c2085tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff03f03cfc3f3f3c3fbf0fe3cfcbf3f23c0f8f03f
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2085t⟩
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tl.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tr.values = true := by
  decide +kernel
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 20517411397
noncomputable def c2086tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc033fc0cff3c3f3f0fffc3ff30fc3c3fc30000c3f030fccc00cf0
noncomputable def c2086tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc100f07f3cc0ff33ffcc0f333fcccffc3030ccfc33033cc
noncomputable def c2086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2086tll c2086tlr
noncomputable def c2086trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03e3f0f83cf20cfc83ff200cc80f323f3f4f3fd3fff430f2
noncomputable def c2086trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcfc3f00cfcf33f3cff8fffe3fcf8f0fe3f3f8f03f
noncomputable def c2086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c2086trl c2086trr
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2086t⟩
theorem c2086tll_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tll.values = true := by
  decide +kernel
theorem c2086tlr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tlr.values = true := by
  decide +kernel
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2086tll c2086tlr (by decide +kernel) c2086tll_closed c2086tlr_closed
theorem c2086trl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086trl.values = true := by
  decide +kernel
theorem c2086trr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086trr.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c2086trl c2086trr (by decide +kernel) c2086trl_closed c2086trr_closed
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 21797411397
noncomputable def c2087t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfcf03e3fcf830f23fff403320f3c80cc10ff3000c1fffc00030fc0c3f3f00cf30f0fd
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2087t⟩
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087t.values = true := by
  decide +kernel
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 2597411497
noncomputable def c2088tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ae69ad7ec22b9d6b5fb08ae694d7ec22b9d535fb08ae60ad7ec0078d7efdac8ae60057ec000027ef18000000000600f15800018000009fbf2722b98135fb0
noncomputable def c2088tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcd529fd801f354a7f6007c8129fd8003294a7f6007ca529fd8000e01f731007c8009fd83c5694fe6f0f15d53f9bc000e9fbf31000c8129fd8
noncomputable def c2088tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036564822460) c2088tlll c2088tllr
noncomputable def c2088tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17365529aa55cd80aa6a957360009aa55cd804a6a957362529aa50001f78c804f9b000048d3c769aa7f60f1dd6a9fd80000000c8057360000aa5
noncomputable def c2088tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf1582bf7cd3c569afdf3573626b5aa55cd95ad6a940788003ead5cd894d6a957365535aa55cd95aa6a957360015aa55cd804d6a9573602b5aa5
noncomputable def c2088tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1595084020389) c2088tlrl c2088tlrr
noncomputable def c2088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038713790424) c2088tll c2088tlr
noncomputable def c2088trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x66d54a53f4f9b55294fd3e6c04a53f419b25294fd3e6c94a53f419b00094fd3e6c00253f4003a53f7e5000e04fdf94000253f7e501e354fdfb419b01294fd
noncomputable def c2088trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23bb02b54fd8eec9ad53f63bb01354fd8eec94d53f63bb55354fd066d5aa53f4f9b56a94fd3e6c0aa53f419b26a94fd3e6c9aa53f63bb00154fd
noncomputable def c2088trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 110329763069) c2088trll c2088trlr
noncomputable def c2088trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7ca53fb3f003354fecfc00c813fb3f01f204fecfc00ca53fb3f01e29fbd638003800389200000190e080003c6438201e20001638003fde3892
noncomputable def c2088trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22b9a6a967f8ae75aa59fe2b9a52967f8ae754a59fe2b982a967f01f2000edde2b9800967f3c760afecfcf1da6bfb3f3c775afecfe2b9812967f
noncomputable def c2088trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33509604159) c2088trrl c2088trrr
noncomputable def c2088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2455470036221) c2088trl c2088trr
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036654475213) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 5 0xad7e9afc15fd53f4a7e04feb5aa6b5056b54d529a8135002a9fbeb54a6a9055354a529481290013f78c0018000), (unpackWindows 8 3 5 0x3c7603e400cc57301e278ac0038000), c2088t⟩
theorem c2088tlll_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlll.values = true := by
  decide +kernel
theorem c2088tllr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tllr.values = true := by
  decide +kernel
theorem c2088tll_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036564822460) c2088tlll c2088tllr (by decide +kernel) c2088tlll_closed c2088tllr_closed
theorem c2088tlrl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlrl.values = true := by
  decide +kernel
theorem c2088tlrr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlrr.values = true := by
  decide +kernel
theorem c2088tlr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1595084020389) c2088tlrl c2088tlrr (by decide +kernel) c2088tlrl_closed c2088tlrr_closed
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038713790424) c2088tll c2088tlr (by decide +kernel) c2088tll_closed c2088tlr_closed
theorem c2088trll_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trll.values = true := by
  decide +kernel
theorem c2088trlr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trlr.values = true := by
  decide +kernel
theorem c2088trl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 110329763069) c2088trll c2088trlr (by decide +kernel) c2088trll_closed c2088trlr_closed
theorem c2088trrl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trrl.values = true := by
  decide +kernel
theorem c2088trrr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trrr.values = true := by
  decide +kernel
theorem c2088trr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33509604159) c2088trrl c2088trrr (by decide +kernel) c2088trrl_closed c2088trrr_closed
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2455470036221) c2088trl c2088trr (by decide +kernel) c2088trl_closed c2088trr_closed
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036654475213) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 3877411497
noncomputable def c2089tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x700ef96d539ce7000003820000000003201000ef00003ba501eb200003ba50000700077abc000f500077cc83d64900000180000000000018001de900000180000001df2da9c05649000038dc
noncomputable def c2089tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1500ef9937000f50000395f0000700003792002b2000774e6ac9310000050f0000000064382000ef0000048e8a8e7000003824c547000003829262a0000038201eb20000048e
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1439153346577282) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xef9000770000300000), (unpackWindows 14 4 5 0xf50001501eb2002b2ac931000ef9262a056494c5478a8e751ce739ce70000700000), c2089t⟩
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tl.values = true := by
  decide +kernel
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tr.values = true := by
  decide +kernel
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1439153346577282) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 10277411497
noncomputable def c2090tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x768003dc8001a01ef7200038079abc7a5a3def6a1e96ef7bda8000fbde6af00006f79a9c01dfbde6e900006f7918000000000600ef4800018000003de6a71e96807bda8
noncomputable def c2090tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf7bcb53bd23def2d40778003ca50000000c8040006f23201000e01ef2d4ef6ef7bdc83bd23dee390006ef7bdc801da3def720ef68f7bdc801dbbdef720ef4ef7b8e4
noncomputable def c2090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1761066440) c2090tll c2090tlr
noncomputable def c2090trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x380726d600003dc9b58ef48f6a6c6000e000de48003ef237923bd3bda9b18000646438201de0001238077ef7bcb5000fbdef2d4ef4ef7bcb500000190e08077ef7948e
noncomputable def c2090trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e988f7b56f7a63bded5bcefbef7b967002bbdee59c07aef7b9677a6201ed5bc00a8f7b96701ea3dee59c07a8003967000fbdc9b58077ef726de002a01ee59cefb8f7b967
noncomputable def c2090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116860630) c2090trl c2090trr
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116898997) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bdec7bd807bdef3bc8c0018000), (unpackWindows 4 3 5 0x1de77a40038000), c2090t⟩
theorem c2090tll_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tll.values = true := by
  decide +kernel
theorem c2090tlr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tlr.values = true := by
  decide +kernel
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1761066440) c2090tll c2090tlr (by decide +kernel) c2090tll_closed c2090tlr_closed
theorem c2090trl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090trl.values = true := by
  decide +kernel
theorem c2090trr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090trr.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116860630) c2090trl c2090trr (by decide +kernel) c2090trl_closed c2090trr_closed
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116898997) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 15397411497
noncomputable def c2091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13ff3ffcf007cfc00c3c3033f03fc
noncomputable def c2091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fbc3f33fccf233f7cfd0cc8c3e
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2091t⟩
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tl.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tr.values = true := by
  decide +kernel
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 16677411497
noncomputable def c2092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccf2f3f4332f0fbffc03043fc00c3c303ff0cfd
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2092t⟩
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  decide +kernel
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 20517411497
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccf2f3f4332f0fbffc03043fc00c3c303ff0cfd
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 21797411497
noncomputable def c2094tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf98ae6d0ed48e317ac3b5318c5eb0ed4e6317ac000038ae670000462b99c00000000600ed48000180000118ac600076c72baa4
noncomputable def c2094tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf98c573400380715cd000038c573400046315cd3b5238e56f4ed4c6395bd0000000c804000456320101da000ee94ed4e6395bd
noncomputable def c2094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940014004) c2094tll c2094tlr
noncomputable def c2094trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2798c62bc00980718af002638c62bc009c6318af01db18ad238003800369200000190e080002c6438201da0001238003c563692
noncomputable def c2094trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7980038df6a5f18c731da97e631cc76a5f1cc731da978071cc73b6a38e62bcedac6398af3b6b98e62bda978e31cc7
noncomputable def c2094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32689559727) c2094trl c2094trr
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31884252629) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcc7318e471cc731cc6318c471880718c57158c0018000), (unpackWindows 4 3 5 0x1da76a40038000), c2094t⟩
theorem c2094tll_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tll.values = true := by
  decide +kernel
theorem c2094tlr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tlr.values = true := by
  decide +kernel
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940014004) c2094tll c2094tlr (by decide +kernel) c2094tll_closed c2094tlr_closed
theorem c2094trl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094trl.values = true := by
  decide +kernel
theorem c2094trr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094trr.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32689559727) c2094trl c2094trr (by decide +kernel) c2094trl_closed c2094trr_closed
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31884252629) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 7717411597
noncomputable def c2095tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30433fc0fff3f3f0000c3f03003cc3fff0
noncomputable def c2095tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3cf03e3fcf830f23c3f4fffd00cc83cf2
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2095t⟩
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tl.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tr.values = true := by
  decide +kernel
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 8997411597
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x768df89ed01db87e27b40005e342010000000c8040004e3420101da000ee95bb58df87cc6ed787e1f30003bf138b400000000600ed48000180000e01de2d1bb580037dc
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xedd806fc2f3b76fc3f0bc0006271a1f01db89c77480768ef1dd200003bc687c003de346923b76fc4d718003800369200011a10e08076800048e000f38d1a48edd80775c6
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc3f037e003bde349c68fc4c778e2717e1e01bc0018000), (unpackWindows 4 3 5 0x3b7603b40038000), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 14117411597
noncomputable def c2097t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff00cc830f23c0f800c1000c3f0300cff0f0fd
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2097t⟩
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  decide +kernel
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 16677411597
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c8f03efc3f400c13c3f403323cff3f0fc0cff3f03c000c3f0303c3f3f3fc
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fff3fe3c3fc33fe3c3fbf0fe3cff833ff
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 20517411597
noncomputable def c2099tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f04f0fd0fff3fffc00307f0fc0cff00ff0000c3f030fc0f3f3fc
noncomputable def c2099tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3fff8f0ff3cffcf03e3c3f833f203cc830f20ffc8f3fe
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2099t⟩
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tl.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tr.values = true := by
  decide +kernel
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 23077411597
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd0fff0fffc0030433fc000c3f0303c3f0f3fc
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fff833ff03ffc33fe0c3c80ff23c0f80ffe
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 2597419297
noncomputable def c2101tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b0b000048d00003de7275afae73b8640000000c8040006f392013bea01ee191afa807b86400000000600ef580001806bea0000600efae73b864
noncomputable def c2101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ad78003dd501dfbce7755f56807bcbd000f9cef2f5f56e73bcbd3beb9de72d5afae779cb501de000f6b4efa8f79cb56bea3de72d4003807bcbd
noncomputable def c2101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108502173) c2101tll c2101tlr
noncomputable def c2101trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ad78000aa63bea04f1b08077800058e000e000de48003ef39792ac2d9de679400000643827d600027965f586f33e59ac2c3de67940006724382
noncomputable def c2101trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7d61bce6dbdf5680097f27d5bbccdfc9f580003b6fab5f9de6b380778f79ae63beb99f1b09afae67c6c2ab5e3de6b38077e779ae6
noncomputable def c2101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853950772930) c2101trl c2101trr
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944182492629) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x673b00f79de47bcef39de6600240018000), (unpackWindows 8 3 5 0x6bea77d5f5855af01defab40038000), c2101t⟩
theorem c2101tll_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tll.values = true := by
  decide +kernel
theorem c2101tlr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tlr.values = true := by
  decide +kernel
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108502173) c2101tll c2101tlr (by decide +kernel) c2101tll_closed c2101tlr_closed
theorem c2101trl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trl.values = true := by
  decide +kernel
theorem c2101trr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trr.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853950772930) c2101trl c2101trr (by decide +kernel) c2101trl_closed c2101trr_closed
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944182492629) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 7717419297
noncomputable def c2102tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da000ee940038077ab500017ad48040000ef5a9d0000bbd6a74ed880777543b6325ddd50ed880725b800000000600ed480001803b6325c96e00000003201
noncomputable def c2102tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c5c392e57db172e4b95f01da3bd6358076aef58d66c5c000e57c076800048e000e000da48000006438201da392ef14076ae4bbc500015a90e08003deb5692
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016560309) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x125dc03baef51deb7ad64b900725c96392c0018000), (unpackWindows 4 3 5 0x3b6203b40038000), c2102t⟩
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tl.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tr.values = true := by
  decide +kernel
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016560309) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 8997419297
noncomputable def c2103tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf46e6ef4ef9807454101de000f2940000f37b9d0000dcdee740038079bbd0000000c804ef9807985c3be746e6170efd80746a800000000600ef480001803bf746d1aa000066f7201
noncomputable def c2103tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7ce03a3699df38368da6701dedcde778077b68adce01de3cde779f380003a67000f9bdde48077800048e000e000de48000006438201de3a373b4077b68dced00017b90e080778e8adce
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029132993857) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x146e403cb7371e6f9bde8da00746d1a3a340018000), (unpackWindows 4 3 5 0x3be603bc0038000), c2103t⟩
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tl.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tr.values = true := by
  decide +kernel
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029132993857) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 10277419297
noncomputable def c2104tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef5a9d00015bd6a75798d6b77540000000c8040005eb52013b6201ddd51798807775400000000600ed480001805e520000600ed8d6b7754
noncomputable def c2104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b158077ae5cc5601deb94003d6b7ab501db7ad6f162bcdeb5bc53b635bd6ab5798d6f5aad8af2000ee94ed88ef5aad5e623bd6ab40038077ab5
noncomputable def c2104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809616805) c2104tll c2104tlr
noncomputable def c2104trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed8d6b25ba5e635ac96e8003deb56923b6201c96e979880725ba01da000123a2bc800048ecc575adeb94000006438200015a90e080038003692
noncomputable def c2104trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b175eb595fcc5d7ad657e2bcd6f58d66c5c000e57f317000395f01da3bd635a2bc8ef58d6cc56000f329b15deb5ccacc577ad7328076d6f58d6
noncomputable def c2104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861197249738) c2104trl c2104trr
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861288164069) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x15adc03bd6f51deb7ad40018000), (unpackWindows 8 3 5 0x8af2bcc4ed880edcc56d8ac0038000), c2104t⟩
theorem c2104tll_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tll.values = true := by
  decide +kernel
theorem c2104tlr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tlr.values = true := by
  decide +kernel
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809616805) c2104tll c2104tlr (by decide +kernel) c2104tll_closed c2104tlr_closed
theorem c2104trl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trl.values = true := by
  decide +kernel
theorem c2104trr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trr.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861197249738) c2104trl c2104trr (by decide +kernel) c2104trl_closed c2104trr_closed
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861288164069) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 15397419297
noncomputable def c2105tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3807bcc5acae04fd2f6b2bfd3f4bd0000fde7276b2b800048d00003de72740788003dad0000000c804f1a807b9643c6bf7ee590f1e813f7b000000000600f1580001803c7bf4fdec00006f39201
noncomputable def c2105tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x235927efbef01e2fde6b9a3590003bef01e29fb3b580038003892000fbce62480788f79ae600019c90e08078a7efdf500000190e0a3590009fdd3c6a04fd924f1afd3f6498d649fa7f74078800058e
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071627461) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xfa7e04ffefd807b7ef23de779ca7ef4fd200240018000), (unpackWindows 5 3 5 0x1e358d6403c40038000), c2105t⟩
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  decide +kernel
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071627461) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 16677419297
noncomputable def c2106tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8553d6e61d000000032013be601e6170ef9f5b985c855201e61d215d8f3d6a83bf6dcf5aa2154800018000000000600ef480001803bf63cf5aa215db73d6a8
noncomputable def c2106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3be6dcf5506a980079ed585523cf5504ef98f3d5418552dcf550670a8003ca5000e01e6ef40778003ca500003cdee740003737b9d4c2a000f294003f5b9bbd
noncomputable def c2106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107966977) c2106tll c2106tlr
noncomputable def c2106trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000de48003e6f779201de000123930a800048e9c2a000123a70ae7adced00000190e08077e7adcedaa61d6e7b55f3875b9ed54c2b9eb73b40005ee4382
noncomputable def c2106trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa619eb6b9df3867adae701dedcde77aa980003ae77ce0000eb9e70ab73d4b601df9eab73a70a8f3d4b69c2b9eab69930a8f3d4b64c2adcf52d80778f379de
noncomputable def c2106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1308597333414) c2106trl c2106trr
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145336663765) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b9e8f3deb7201e5b9b8f37cdef9eb40018000), (unpackWindows 9 3 5 0x4e154c2a77cdf38553001df0aa40038000), c2106t⟩
theorem c2106tll_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tll.values = true := by
  decide +kernel
theorem c2106tlr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tlr.values = true := by
  decide +kernel
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107966977) c2106tll c2106tlr (by decide +kernel) c2106tll_closed c2106tlr_closed
theorem c2106trl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trl.values = true := by
  decide +kernel
theorem c2106trr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trr.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1308597333414) c2106trl c2106trr (by decide +kernel) c2106trl_closed c2106trr_closed
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145336663765) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 20517419297
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da000ee940038077ab500017ad48040000ef5a9d0000bbd6a74ed880777543b6335ddd50ed880735b800000000600ed480001803b6335cd6e00000003201
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c5c39ae77db172e6b9df01da3bd6358076aef58d66c5c000e77c076800048e000e000da48000006438201da39aef14076ae6bbc500015a90e08003deb5692
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020754613) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x135dc03baef51deb7ad66b980735cd639ac0018000), (unpackWindows 4 3 5 0x3b6203b40038000), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020754613) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 21797419297
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf56e6ef4ef9807554101de000f2940000f37b9d0000dcdee740038079bbd0000000c804ef9807985c3be756e6170efd80756a800000000600ef480001803bf756d5aa000066f7201
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7ce03ab6b9df3836adae701dedcde778077b6aadce01de3cde779f380003ae7000f9bdde48077800048e000e000de48000006438201de3ab73b4077b6adced00017b90e080778eaadce
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029137192257) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x156e403cb7371e6f9bdeada80756d5a3ab40018000), (unpackWindows 4 3 5 0x3be603bc0038000), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029137192257) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 7717419397
noncomputable def c2109tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cfc033fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c2109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd3f3f7ffcc003040fc1fc333fcccff033f30cffc33f3cc
noncomputable def c2109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c2109tll c2109tlr
noncomputable def c2109trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff23c0f830f20f3c833f23fff403323cff40ffd0fff40f32
noncomputable def c2109trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3c000f3c03cfc0f3f3f8f3fe3ccf8ff3e3c3f8fffe
noncomputable def c2109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c2109trl c2109trr
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2109t⟩
theorem c2109tll_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tll.values = true := by
  decide +kernel
theorem c2109tlr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tlr.values = true := by
  decide +kernel
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c2109tll c2109tlr (by decide +kernel) c2109tll_closed c2109tlr_closed
theorem c2109trl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109trl.values = true := by
  decide +kernel
theorem c2109trr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109trr.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c2109trl c2109trr (by decide +kernel) c2109trl_closed c2109trr_closed
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 20517419397
noncomputable def c2110tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc033fc0cff3c3f3f0fffc3ff30fc3c3fc30000c3f030fccc00cf0
noncomputable def c2110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc13c3f7ffcc0030403c10f333fcccffc3030ccfc333f3cc
noncomputable def c2110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2110tll c2110tlr
noncomputable def c2110trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc8f03e0c3c83cf20cfc8fffd00cc80ffd0cff4f3fd0fff40f32
noncomputable def c2110trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfcf03f3f0fc033f3f3f8f3fe3ccf8ff3e3c3f8fffe
noncomputable def c2110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c2110trl c2110trr
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2110t⟩
theorem c2110tll_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tll.values = true := by
  decide +kernel
theorem c2110tlr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tlr.values = true := by
  decide +kernel
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2110tll c2110tlr (by decide +kernel) c2110tll_closed c2110tlr_closed
theorem c2110trl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110trl.values = true := by
  decide +kernel
theorem c2110trr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110trr.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c2110trl c2110trr (by decide +kernel) c2110trl_closed c2110trr_closed
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 2597419497
noncomputable def c2111tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x777b2018dda97d5fe2376d5f57f80000000c804f1bbfbd9ec00000000600f1580001803c6e01f67b237680097f8
noncomputable def c2111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e297f7b74003807ddc5000efef7714f1b812feb500003eef67400077bbd9d01e2000fab4f1bbeafeb5
noncomputable def c2111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3245921535117) c2111tll c2111tlr
noncomputable def c2111trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e2000163800000643820001bd90e0af3c012faf58de60027d86379a5f5f618de757d7d86f3c3eafaf5
noncomputable def c2111trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8de757f71de3798003c778de697f71dc0788fbbbee000fddee248f1b813e6ce3c6efaf9b38078f7bbbee
noncomputable def c2111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538578) c2111trl c2111trr
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32436641501) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1fded5fd4bfa01f7bdd8fbbeef757d52fabeaf025e00240018000), (unpackWindows 5 3 5 0x1e378de603c40038000), c2111t⟩
theorem c2111tll_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tll.values = true := by
  decide +kernel
theorem c2111tlr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tlr.values = true := by
  decide +kernel
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3245921535117) c2111tll c2111tlr (by decide +kernel) c2111tll_closed c2111tlr_closed
theorem c2111trl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trl.values = true := by
  decide +kernel
theorem c2111trr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trr.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538578) c2111trl c2111trr (by decide +kernel) c2111trl_closed c2111trr_closed
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32436641501) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 3877419497
noncomputable def c2112tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d5afdedfc2d56bf7b7f08d5a01edfc0f1a807b9e43c6afdee792d56807b7f04daafded2f136a807b4bc9daa01ed2f1365800018000000000600f1580001809d96000060276abf7b4bc
noncomputable def c2112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe01ef314003bf7bcc54dabbdbf6d676a8f6fdb53c6bbdbf6d676aef6fdb53c6a3dbf6d6a9b0003dadacec000f6b40006f79c9d0001bce48040000f79c9d01e2000f6b536a8f6fdb5
noncomputable def c2112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2112tll c2112tlr
noncomputable def c2112trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfbce624936a8f7c6a6acec0001638078800058eaa6c0001638003800389200000190e0ad54bf7be598d66fdef966d54807be59aa6db7ef756b3b6dfbdd58d6601ef9640006724382
noncomputable def c2112trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb553b7eedbe359edfbb6fb552000edbea9b6f6faeeacedbdbebba3598003b6faa6c3dbebb80788f79ae601e3bde6b98f1a8f7c6ce4dabbdf1a9a76aef7c6a63c6bbdf1b3ab3b0f6faee
noncomputable def c2112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708664207014) c2112trl c2112trr
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32461798869) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1fbdedfb00f7bde47bcef39dede3dbc0018000), (unpackWindows 10 3 5 0x2b3b55369daa9b54f1ac6b301e36aa40038000), c2112t⟩
theorem c2112tll_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tll.values = true := by
  decide +kernel
theorem c2112tlr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tlr.values = true := by
  decide +kernel
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2112tll c2112tlr (by decide +kernel) c2112tll_closed c2112tlr_closed
theorem c2112trl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112trl.values = true := by
  decide +kernel
theorem c2112trr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112trr.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708664207014) c2112trl c2112trr (by decide +kernel) c2112trl_closed c2112trr_closed
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32461798869) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2113M : Machine 4 := unpackMachine4 8997419497
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf25dead4ed880725bd0000bbd6a740768003ba5000e01dead4000000320100017ad4804ed880777d400000000600ed480001803b6325ddf500000ef5a9d
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c5e392e57db17ae4b95f01da3bd6358076aef58d66c5e000e57c076800048e000e000da48000006438201da392ef14076ae4bbc500015a90e08003deb5692
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020265964989) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x125dc03baef51deb7ad64b900725c96392c0018000), (unpackWindows 4 3 5 0x3b6203b40038000), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020265964989) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 10277419497
noncomputable def c2114tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x38077ab53b6201e6eb4ed8e6f9bad00017bd6a740005eb520100003bd6a740768003ba53b639bddf51b15df37cc83b6201ddf51b158003cc800000000600ed480001806c563cdf3200000003201
noncomputable def c2114tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6c5e3cde57db17df3795f01db7bd6358ed8e6f25be01da3bd6359b17800395f000f7ad5a48076800048e000e000da48000006438201da3cdef14076df37bc500015a90e08ed880725be
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047493301) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19be403cdf371e6f9bdc03bdef51deb7ad40018000), (unpackWindows 4 3 5 0x3b6203b40038000), c2114t⟩
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114tl.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114tr.values = true := by
  decide +kernel
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047493301) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 15397419497
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xefa813d6c5000e01ef2f4003f5bbcbdac6e04f66d40003779c9d01de000f6b6b1bf67d9b5ac6e000123400000032010001bce4804efa807b8e400000000600ef580001803bebd6ee3900000f79c9d
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f58cfadbef7d62000efbdf58a7adbef01de3de6b980038003792000fbce5e48077b779ae600019c90e09f58cfb3edd00000190e09f588009edd01de9eb7754077cfaddd57d629ecfb74077800058e
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029440001733) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3b3e813deb7601edbbc8f79de733ecd3d9cfad4f5a00240018000), (unpackWindows 5 3 5 0x1df57d6203bc0038000), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029440001733) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 16677419497
noncomputable def c2116tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5eb52017ce201ddf91f38e5777e40000000c804ed880777d400000000600ed480001807cd20000600ed8e5777d4
noncomputable def c2116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f38aef95bd3b623be56f5f388ef95bd3b62bbe56f40038077ab50000bbd6a740768003ba58be6000ee94003e577ab5
noncomputable def c2116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15686301) c2116tll c2116tlr
noncomputable def c2116trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22f9800048e00000190e0800056a438201da0001239b17e577ccd8be77caef15b178077ccd9c5e01df336717e577ccd
noncomputable def c2116trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2717df2b9df6c5e000e77e71780039df6c5f7cae77c0768ef58d6000f7ad5a4a2f98ef98ae8be6bbe62b8076aef58d6
noncomputable def c2116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538066) c2116trl c2116trr
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31909395397) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x177c8ef9caee01dd77a8ef5bd6b7cac0018000), (unpackWindows 8 3 5 0x8be6f9c4ed8ce2f6c5e03b40038000), c2116t⟩
theorem c2116tll_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tll.values = true := by
  decide +kernel
theorem c2116tlr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tlr.values = true := by
  decide +kernel
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15686301) c2116tll c2116tlr (by decide +kernel) c2116tll_closed c2116tlr_closed
theorem c2116trl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trl.values = true := by
  decide +kernel
theorem c2116trr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trr.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538066) c2116trl c2116trr (by decide +kernel) c2116trl_closed c2116trr_closed
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31909395397) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 20517419497
noncomputable def c2117tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x768003ba50000000c8040005eb520100003bd6a74ed880735bc00000000600ed480001803b6201e56b0ed880777d4
noncomputable def c2117tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b158003ce701da3bd6359b158003ccf6c5e000e77c003800369200000190e0800056a438201da0001238003deb5692
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940014261) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x771deb7ad40018000), (unpackWindows 4 3 5 0x3b6203b40038000), c2117t⟩
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tl.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tr.values = true := by
  decide +kernel
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940014261) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 21797419497
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf35dead4ed880735bd0000bbd6a740768003ba5000e01dead4000000320100017ad4804ed880777d400000000600ed480001803b6335ddf500000ef5a9d
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c5e39ae77db17ae6b9df01da3bd6358076aef58d66c5e000e77c076800048e000e000da48000006438201da39aef14076ae6bbc500015a90e08003deb5692
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020270163389) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x135dc03baef51deb7ad66b980735cd639ac0018000), (unpackWindows 4 3 5 0x3b6203b40038000), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020270163389) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 7717419597
noncomputable def c2119tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf3fff0fc0f0333cfc3c3fcf0000c3f03000cc3f3f0
noncomputable def c2119tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff40cc103f04f0fdfcff3fffcffcf3f0fcff3f000c1
noncomputable def c2119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c2119tll c2119tlr
noncomputable def c2119trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f83cf20cfc83ff200cc80f3203ff43ffd3fff430f2
noncomputable def c2119trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c0ccf3f33cf3cf3cff8fffe3fcf8f0fe3f3f8f0cf
noncomputable def c2119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c2119trl c2119trr
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2119t⟩
theorem c2119tll_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119tll.values = true := by
  decide +kernel
theorem c2119tlr_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119tlr.values = true := by
  decide +kernel
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c2119tll c2119tlr (by decide +kernel) c2119tll_closed c2119tlr_closed
theorem c2119trl_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119trl.values = true := by
  decide +kernel
theorem c2119trr_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119trr.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c2119trl c2119trr (by decide +kernel) c2119trl_closed c2119trr_closed
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 20517419597
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fd0cff400c10fff3fffc03f07f0fc0cff00ff0000c3f030fc0f3f3fc
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcf0ff3cff8fffe3cffc3ff23c0f830f200cc80f320cfc8f0fe
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 1317427297
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8cfdf3f4332f3300c100c3c3033330c1
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcff8ffefffbc3efcc8cf2f3c83fe
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 2597427297
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c3233f7cfd00c80010304ccc00c3c30f3330c1
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00f0ffb3fe3ff8cf2f3c8f320ccb332fccbc3e
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 3877427297
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8cfdf3f4032f3300c100c3c3033330c1
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec03c3fecff8ffe33cbcf2ccc8f32fccbc3e
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 10277427297
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cffefffbc3e0cc8cf20ff8c3233f7cfdf330030f0c0ccc0307c32
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 16677427297
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc8cfdf3f4c32f3300c100c3c3033330c1
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3fe3ffbffef3cbc3e3ccbf3233c83fe
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 20517427297
noncomputable def c2126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fd00304f0fd0ff3033cc3cf30ffcc3ffc0f3f00ffc0f0f0000c3f0300cfc0f0cc
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff0ffccffff03ffc03f303fcc3ff03ff8f03e0cff830f20fff4033203fc83ffe
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2126t⟩
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tl.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 21797427297
noncomputable def c2127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0ffc0fff03c33033f0000c3f0303c3c0f3f0
noncomputable def c2127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd3cf043fc13ff04f0c10ff30ffcc0030433c1
noncomputable def c2127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2127tll c2127tlr
noncomputable def c2127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3e3c0f8333e03cf830f203ff43ffd00cc80ff2
noncomputable def c2127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff30fffc3ff33ffcc0ff03ff83ffef00ffc0ff
noncomputable def c2127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2127trl c2127trr
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2127t⟩
theorem c2127tll_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tll.values = true := by
  decide +kernel
theorem c2127tlr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tlr.values = true := by
  decide +kernel
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2127tll c2127tlr (by decide +kernel) c2127tll_closed c2127tlr_closed
theorem c2127trl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127trl.values = true := by
  decide +kernel
theorem c2127trr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127trr.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2127trl c2127trr (by decide +kernel) c2127trl_closed c2127trr_closed
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 23077427297
noncomputable def c2128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3ffbffef0f8cf2f3c83fef3f40c133f4ccc00c3c30f330332
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2128t⟩
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  decide +kernel
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 2597427497
noncomputable def c2129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f7cfc00c3c3033f3001
noncomputable def c2129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefffbc3ef0c833233c83fe
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2129t⟩
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tl.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tr.values = true := by
  decide +kernel
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 3877427497
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8cfdf3f7032f3f00c100c3c3033f30c1
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef03c3fecff8ffe33cbcf2ccc8f32fccbc3e
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 10277427497
noncomputable def c2131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3ffbffef0f8cf230f83fef3f40c133f4cfc00c3c30f3f0332
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2131t⟩
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  decide +kernel
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 14117427497
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ff8cf2f0f8ffef3f40c133f4cfc00c3c30f3f0332
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 15397427497
noncomputable def c2133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcffefffbc3e33c8c3e0ffbcfd0304cfdf3f0030f0c0cfcf004332
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2133t⟩
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  decide +kernel
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 16677427497
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffef0f833233c83fef3f40c133f4cfc00c3c30f3f3c32
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 20517427497
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ff8cf2f0f8ffef3f40c133f4cfc00c3c30f3f0332
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 21797427497
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ff8cf2f0f8ffef3f40c133f4cfc00c3c30f3f0332
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 1317435237
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c133f7cfd03330cc00c3c3000300c1
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fcf23ccbf3233cbc3e
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 1317435297
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8cfdf3f4332c3300c100c3c3003330c1
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc3efcc8cf2f3c800f
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 1317435377
noncomputable def c2139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcf2fcc8cf2f0f833233f7cfdc330030f0c00cc0304f32
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2139t⟩
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  decide +kernel
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 1317435437
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c133f7cfd03f30fc00c3c3030f00c1
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fcf23ccbf3233cbc3e
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 1317435477
noncomputable def c2141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8cfdf3f4332c3f00c100c3c3003f30c1
noncomputable def c2141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cc3efcc8cf2f3cbc3e
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2141t⟩
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  decide +kernel
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 1317435577
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320304cfdf3f40fc00c3c30f0f30fc
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff3f83cf3f3fc3e0fc8ff2ffc8cfe
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 2725435217
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cfc3f0f83c3ff0c33233f7cfd03f4030f0c00c1c3f4cf2
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 2853435217
noncomputable def c2144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f403d03f40c100c3c3000070c1
noncomputable def c2144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8c32f3f4032c0cbc32
noncomputable def c2144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2144tll c2144tlr
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cf003c0cf0f3cfc30f0f3c3030ccf2f3cbc3ec30ffc3
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2144t⟩
theorem c2144tll_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tll.values = true := by
  decide +kernel
theorem c2144tlr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tlr.values = true := by
  decide +kernel
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2144tll c2144tlr (by decide +kernel) c2144tll_closed c2144tlr_closed
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 3045435217
noncomputable def c2145tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xdfc99d0000000003201000007f268201000007f1fc2013b7711bf2fcf0000000000018001dab000001803b7710006fcf03b771cbf2fcf0
noncomputable def c2145tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6438201db400df97dd01db47e5f97dd000147e5fc7cd000077e5fc9b501dbb00df9bc501dbb7e5f9bc5000f4000037dd
noncomputable def c2145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1017907264429) c2145tll c2145tlr
noncomputable def c2145trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xedcbf8fdf2000ed1bf93da201dbb7e5fc8be01dbb00dfc8ce000077f26869200000e3f84382000ed0000058e0000700003692000077f1fc692
noncomputable def c2145trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xedcbf37a6f00000cbf8fe53000ed1bf37a6f000ed1bf2fe5300000cbf93a1f0000700077a37000070006fe53000edcbf2fe53
noncomputable def c2145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 469316611) c2145trl c2145trr
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3838854018) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 5 0x7f1fc7e5fc00dfc7e5f900df91bf93cbf8fcbf2f1bf2f0006f7f2680000300000), (unpackWindows 4 4 5 0x1dbb000ed0000700000), c2145t⟩
theorem c2145tll_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145tll.values = true := by
  decide +kernel
theorem c2145tlr_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145tlr.values = true := by
  decide +kernel
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1017907264429) c2145tll c2145tlr (by decide +kernel) c2145tll_closed c2145tlr_closed
theorem c2145trl_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145trl.values = true := by
  decide +kernel
theorem c2145trr_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145trr.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 469316611) c2145trl c2145trr (by decide +kernel) c2145trl_closed c2145trr_closed
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3838854018) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 3365435217
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cff3f0f83f3ffcc33233f7cfd03f4030f0c00c1c3f4cf2
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 3493435217
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c833233f7cfd30cb03d03f700100c3c3003070fd
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cff3ffcfcf3f0f8cf30fcfc0f
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 3813435217
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c0fcf0cfcc30f23c0f80ff303ff4f0fd00ff400c1000c3f030303f40332
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 3877435257
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc8cfdf3f4c32c0040c100c3c3030330c1
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0fe0f3f3cff3cbc3e3ccbf3233c80fe
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 3877435277
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccbcfdc0c8c3203070c100c3c303030cfd
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0fe0f3f3cff3cbc3e3ccbf3233c80fe
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 3877435397
noncomputable def c2151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb33200c8c32f0cb0c133f4c0c00c3c300307cfd
noncomputable def c2151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc03c3cfcf3c0fec3fbcf2fcc8cf2f0f800f
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2151t⟩
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tl.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tr.values = true := by
  decide +kernel
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 3877435437
noncomputable def c2152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbcfd0ccb33203070c100c3c3030f0cfd
noncomputable def c2152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0fe33cbcf2f0fb0fe
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2152t⟩
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  decide +kernel
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 3877435457
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8cfdf3f4332f0040c100c3c3030f30c1
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff0f80fe33cbcf230fb0fe
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 3877435477
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccbcfdf0c833203070c100c3c3030f0cfd
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff0f80fefcc8cf2f3cb0fe
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 3877435577
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbcfd0ccb33203070c100c3c3030f0cfd
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0fe33cbcf2f0fb0fe
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 5221435217
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304cfd00c3c300307cfd
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cff3cbc3e000f0cf
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 5285435217
noncomputable def c2157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c3200cb032f0cb0c133f400100c3c300307cfd
noncomputable def c2157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c003003fcf2fcc8cf2f0f80cf
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2157t⟩
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tl.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tr.values = true := by
  decide +kernel
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 5349435217
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320cc8cfdf3f40c100c3c30c304032
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf000c00f33cbcf2f0f80cf
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 5413435217
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304cfd00c3c300307cfd
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cff3cbc3e000f0cf
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 5541435217
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33332f0cc83332c0ccbf0fd00cc8c332f030700c130307f030000c3003000304f0fd
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff033f000f3033c33cffc0fbf0f23c0fb30f2fccc830f23c3c80003
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 2) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 2) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 2) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 5605435217
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320ccb032f3f403230c80c1c30400100c3c30c004cfd
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3fc3e000ccf23ccbf32f3c800f
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 5669435217
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c8cfdf3f40c100c3c30c304032
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c003003fcf2fcc8cf2f0f80cf
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 5733435217
noncomputable def c2163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2f0fbf32ccc8f3233c8cfdf3f40c100c3c30c304332
noncomputable def c2163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3f00f303fc03c00cc03003fc0f
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2163t⟩
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  decide +kernel
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 5925435217
noncomputable def c2164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf23ccbf320cc8cfdf3f733203f40c1c307c3000c0c3030070fd
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33c00f033c3cf3fcc3f3cfcfc3e00fb03e00cfff3
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2164t⟩
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 5989435217
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332c304cfd00c3c300307cfd
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf00cc00f33cbcf2f0f80cf
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 6053435217
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c304cfd00c3c300307cfd
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cff0cc00ff0f803330cc0cf
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 6245435217
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304cfd00c3c300307cfd
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cff3cbc3e00cf0cf
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 6309435217
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2ccc8f32fcc8cfdf3f40c100c3c30c304332
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf00cc00ff3c8c3ef0f80cf
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 6373435217
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcf00f300fcc0033cc3c8f03e003ccc33200ccb0332c03040030fc0c000c13c3f430f2
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3c0fcfc3f3c33cf00f3f03cfccf3c00cf0003f000f0ffcc0ff3c3fcccff3cffccc0cf
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 7717435237
noncomputable def c2170tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d103de2cf28840f78b3c45103de2cf0f3ec77f8b03cfa3dfe2c1f3e8f7f8b07cfb1dfe2c00000f78b1c422800010326ba000040c3cd6000060000000001804510000060174400001807cd600006000004778b1c
noncomputable def c2170tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x422c01eff826ba477f444002c01eff826ba0f7f4449ae91de2cf108a0f7f44442291dfd111f35c778b3c5d111de2cf0f35c778b3ca2111de2cf1f358f78b3c42283de2cf26ba0f78b3c45111de2cf108a4778b3c
noncomputable def c2170tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045169670972) c2170tlll c2170tllr
noncomputable def c2170tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x451001ed1f0f35eff1a6c7cd7bfc69b1f358003a6ca210000e9b0f358003a6ca211bfc69b114b7e3bfe0a22df8eff826bb7e3bfe0002df8eff826bb007bfe0452c01eff8174b007bfe0422df8eff8174b7e3bfe0
noncomputable def c2170tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x42283dfd964f358f7f6597cd63dfd9651440f7f65900003dfd9668840f7f6595d103dfd9656f98003dad01e6000f6b50f98003dad4228000d8851447e3b47c5d11f8ed1f000000032019ae8000d8868f98003dad
noncomputable def c2170tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1598802080892) c2170tlrl c2170tlrr
noncomputable def c2170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2786092105696) c2170tll c2170tlr
noncomputable def c2170trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x43e600016380006fec38201e6000163a8f9eff1df543e7bfc77d56f9eff1df500000190e0a6ba477f6597cd71dfd96508a477f6595d111dfd964000477f659a2111dfd965144477f6593cd71dfd964079eff1df5
noncomputable def c2170trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x451e3dfe6ca8878f7f9b29ade3dfe6c80038f7f9b2421e000e6ca6b780039b2421e3dfe6c96f9efeceae01e7bfb3ab90f9efeceae4229bfb1e8800380039924511bfb1e897446fec7a29ae9bfb1e8a8f9efeceae
noncomputable def c2170trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578803135886) c2170trll c2170trlr
noncomputable def c2170trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa3e601ed7f90f9807b5fe5be601ed7f9f35efec7d2a211bfb1f48f35efec7d201e601ed7f8f35806c7d25d1f1dfe6ca884006c7d29adf1dfe6c8003c77f9b2421f1dfe6ca887c77f9b2451f1dfe6c9f35806c7d2
noncomputable def c2170trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1747fe3bc4f9adff8ef13d147fe3bc4f421ff8ef13d747807bc4f000ff8ef13e887fe3bc4f9ade01ef13d087807bc4fa21e01ef13e8f9fe3b5fe43e7f8ed7f96f9fe3b5fe000e01ef13d147807bc4f
noncomputable def c2170trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32747271678) c2170trrl c2170trrr
noncomputable def c2170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599757351346) c2170trl c2170trr
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661285361241) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x11dfc7bffe3b00f7bfc40018000), (unpackWindows 18 3 5 0x26ba2114a3e6b7cd0f980f35d1e8a3e6b7d10f421ef9acf35ae88451144200038000), c2170t⟩
theorem c2170tlll_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tlll.values = true := by
  decide +kernel
theorem c2170tllr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tllr.values = true := by
  decide +kernel
theorem c2170tll_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045169670972) c2170tlll c2170tllr (by decide +kernel) c2170tlll_closed c2170tllr_closed
theorem c2170tlrl_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tlrl.values = true := by
  decide +kernel
theorem c2170tlrr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tlrr.values = true := by
  decide +kernel
theorem c2170tlr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1598802080892) c2170tlrl c2170tlrr (by decide +kernel) c2170tlrl_closed c2170tlrr_closed
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2786092105696) c2170tll c2170tlr (by decide +kernel) c2170tll_closed c2170tlr_closed
theorem c2170trll_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trll.values = true := by
  decide +kernel
theorem c2170trlr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trlr.values = true := by
  decide +kernel
theorem c2170trl_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578803135886) c2170trll c2170trlr (by decide +kernel) c2170trll_closed c2170trlr_closed
theorem c2170trrl_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trrl.values = true := by
  decide +kernel
theorem c2170trrr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trrr.values = true := by
  decide +kernel
theorem c2170trr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32747271678) c2170trrl c2170trrr (by decide +kernel) c2170trrl_closed c2170trrr_closed
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599757351346) c2170trl c2170trr (by decide +kernel) c2170trl_closed c2170trr_closed
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661285361241) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 7717435257
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0323c3f7f0fd30f0400c100f07c3c1ffc303f0c3fc33f00c000c3f03003c33c001
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cf0cf3cf3cf3c3fbf3f23c0fbf0fe0cfcbff320c3c83f3200cc80f323fcc8f3f2
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 7717435277
noncomputable def c2172tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0c33c33cf0c0fc300f0c000c3f0303c0330f0c
noncomputable def c2172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cbc032cc0c8f0fdffc3000c1c0307f0fd
noncomputable def c2172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c2172tll c2172tlr
noncomputable def c2172trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcb30f200fcbc33200ccb033230cc830f2
noncomputable def c2172trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30fef0fc8f03e0c3f833cf
noncomputable def c2172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2172trl c2172trr
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2172t⟩
theorem c2172tll_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tll.values = true := by
  decide +kernel
theorem c2172tlr_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tlr.values = true := by
  decide +kernel
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c2172tll c2172tlr (by decide +kernel) c2172tll_closed c2172tlr_closed
theorem c2172trl_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172trl.values = true := by
  decide +kernel
theorem c2172trr_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172trr.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2172trl c2172trr (by decide +kernel) c2172trl_closed c2172trr_closed
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 7717435337
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333fcc3c33c0c0c33f0c0033cf0ffc033000c3c30fcc0c0c
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcffffbf3ef3f83cf3fc833233c8ffd33f7cfdfff7c3e
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 7717435357
noncomputable def c2174tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x78b778a3c3c578a5fb81ff9e2974347fe78a5da81ff9800043401e28de28f00000f78a1c0001dde287000052f818000000000600f1580001807fe60001031ff980006a0
noncomputable def c2174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x606438200018a10e0a2ffd2eddcd8bff4ba37362ff800ddcd00000190e08078d2fddad000fbc52f140006f142010000000c8040005f0320101e2000f6b62ff8008dcd
noncomputable def c2174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2197381805172) c2174tll c2174tlr
noncomputable def c2174trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1781bbfe23c5f76eff88f17811bfe201e3dde1f48f17807bfe23c5f746ff880788f787d201e28de1f48003df0389201e34be16380038003892000fbc52248078b7787d2
noncomputable def c2174trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1781bbc7f3c5f76ef1fcf17811bc7f000e01ef11c003dfbbc473c5f746f1fe2ffd2ed9ee8bff4bf67ba2ffd2e89ee8bfe000e7ba2ff80089ee8bfe00367b80006297c1f
noncomputable def c2174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037200768994) c2174trl c2174trr
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346473870) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x52fdbf7776ec0dddd1b023601efbbc377846f03de297c6297de294bb4006d2e800117c0c0018000), (unpackWindows 5 3 5 0x45ff01e278bc0038000), c2174t⟩
theorem c2174tll_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tll.values = true := by
  decide +kernel
theorem c2174tlr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tlr.values = true := by
  decide +kernel
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2197381805172) c2174tll c2174tlr (by decide +kernel) c2174tll_closed c2174tlr_closed
theorem c2174trl_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174trl.values = true := by
  decide +kernel
theorem c2174trr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174trr.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037200768994) c2174trl c2174trr (by decide +kernel) c2174trl_closed c2174trr_closed
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346473870) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 7717435477
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd0304cfdf3f0f3cfcf3ffcf0f3cf0ffc033000c3c30fcc033c
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff3fbc3efcfbffe3fc8cf2f3c8332fff7c32fccbff2
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 7717435537
noncomputable def c2176tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf00fc3f3000c3c300cc00f0
noncomputable def c2176tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff00fc0cf0f3cfcf0cfc
noncomputable def c2176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2176tll c2176tlr
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcfef0fbf3efff8cf2fff4332f3f40c10f04cfd3ff4ff2
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2176t⟩
theorem c2176tll_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tll.values = true := by
  decide +kernel
theorem c2176tlr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tlr.values = true := by
  decide +kernel
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2176tll c2176tlr (by decide +kernel) c2176tll_closed c2176tlr_closed
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 7717435557
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cff3e0cf3c3cf200cc830f23c0f8f0fd003040cc1fffc00030fc0c3f3f003cf0fffd
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 7717435577
noncomputable def c2178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c2178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7ffc3cf3f3cf3f00c1
noncomputable def c2178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2178tll c2178tlr
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cffe33fbcfefffbf3ef0f8f3e3fc833203c8cf230f80fe
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2178t⟩
theorem c2178tll_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tll.values = true := by
  decide +kernel
theorem c2178tlr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tlr.values = true := by
  decide +kernel
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2178tll c2178tlr (by decide +kernel) c2178tll_closed c2178tlr_closed
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 9125435217
noncomputable def c2179t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c30f23c0f80cc303cf4f0fd000c3f030003040332
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c2179t⟩
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 2) c2179t.values = true := by
  decide +kernel
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 9381435217
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d3c3f7fff0003040cc1fc3c3fcf0000c3f03000cc3f3f0
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cff3e0330c33cf0f3c8f03e3fff403320c3c8f33e
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 9445435217
noncomputable def c2181tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x128a0805bb7d735cc80000000c805bb78075cc800000000600ed580001806dde01d7321b77d735cc8
noncomputable def c2181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190e08edbe6b9abd3b779ae6af4edb8eb9abd00003aca2740768003aad000f9aca2d4edd8eb9abd
noncomputable def c2181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77799937) c2181tll c2181tlr
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1db5cd65bc003807593701db5cd657c00056514033b779ac9f18076d651dca0001594647cedd8eb27c601db5946e88edb8eb27c6000f28a1a48000464438201da00016380038003692000f28c9a48edbe6b27c6
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72369026) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ae475cd73500eb9ac87594a32aca328a00018000), (unpackWindows 5 3 5 0x1dbb3b6e03b40038000), c2181t⟩
theorem c2181tll_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tll.values = true := by
  decide +kernel
theorem c2181tlr_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tlr.values = true := by
  decide +kernel
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77799937) c2181tll c2181tlr (by decide +kernel) c2181tll_closed c2181tlr_closed
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72369026) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 9509435217
noncomputable def c2182t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c0cc30cf3cf03e0c3c83cf23fcf8fffd03cf4f0fdfffc00030fc0c3f3f0003040332
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2182t⟩
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182t.values = true := by
  decide +kernel
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 9573435217
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3f4f3fd03cf7fff000304f0fdff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c03030000c0c030330cfc3e3ccf83cf200cc830f23c0f8ff3e
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 9765435217
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x13a10e08004eef47cd00000190e08edeeefbbc5000fbbd26d4ede8efbbc500123bd1f340000ef499d000149d080400051f82016f637ddf74000000001803b560000601bd88077dd00000000c8040768003bad
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x76df77a7700017a3f09c0038077a3700017a4d20c076de93ed201db7a3fb880005e93a1f3b7a3bd2338ede8ef48be3b7bbbd22f8003d27469201da00016380038003692000f47e1a48edeeef48ce
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66077570) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xddf63bee8fc5f7700efbbd077a5274bd277a3c0018000), (unpackWindows 4 3 5 0x3b7a03b40038000), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66077570) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2185M : Machine 4 := unpackMachine4 9893435217
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcfd3fff40f3d000f40c3d3c3f7f3f0fffc3fc30000c3f030ffcc000c1
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0c03c3c0f0fc3cff3e003ccf03e0c3c83cf23f0f80cf3
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 10213435217
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33203cf4f0fd3fff7fff0000c3f030fcfc000c1
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c0ff30cf3c0cf30f3c8f03e3fcf803f3
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 10405435217
noncomputable def c2187t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c33cf3c0f803320c3c80f3e00ff400c13c3f433f0000c3f0300ffc00ffd
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2187t⟩
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187t.values = true := by
  decide +kernel
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 10661435217
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f7fff0003040cc10cfc3f3f0000c3f03003cc03ff0
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cff3e03f0c33cf0f3c8f03e3fff403320c3c80f3e
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 10853435217
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd3fff4f0fdfffc000c13f3f433f0fcfc3fc30000c3f030ffcc03ff0
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0300c0f0303f0c0f3e3fcf8f03e0c3c83cf23f0f80003
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 11173435217
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf03cf830f23c0f80ff303ff400c13c3f433f0000c3f0300ffc00332
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 11493435217
noncomputable def c2191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30cf3cf03e00cc830f203cf800c13c3f433f0000c3f0300ffc00ffd
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2191t⟩
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191t.values = true := by
  decide +kernel
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 11621435217
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffd003040cc13c3f7f3f0000c3f03003cc3fff0
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c0f0f0cf3cff3e0c3c83cf23c0f80c03
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 11813435217
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30f23c0f8f0fd000c3f030003040332
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c0f0f0033c03c300c0c0f030030c000f
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 11941435217
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff400c13c3f4fcfdffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0300c0f0f0cf3cfc3e0c3c83cf23c0f8ff3e
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 12133435217
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff400c13c3f4fcfdffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c0c0303c3c33cf3f0f8ff3e0c3c83cf23c0f80003
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 12325435217
noncomputable def c2196tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc043ff0fffc033f0000c3f0300fcc3f3f0
noncomputable def c2196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff43cfd0cff4f0fd0cf043fc10c3f40cfd
noncomputable def c2196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2196tll c2196tlr
noncomputable def c2196trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf80c3e03cf83cf23fff403320c3c8f03e
noncomputable def c2196trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf03f3c0f0f03ccc03f303fcc03cf
noncomputable def c2196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2196trl c2196trr
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2196t⟩
theorem c2196tll_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tll.values = true := by
  decide +kernel
theorem c2196tlr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tlr.values = true := by
  decide +kernel
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2196tll c2196tlr (by decide +kernel) c2196tll_closed c2196tlr_closed
theorem c2196trl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196trl.values = true := by
  decide +kernel
theorem c2196trr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196trr.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2196trl c2196trr (by decide +kernel) c2196trl_closed c2196trr_closed
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 12453435217
noncomputable def c2197tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c2197tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff4f3fdfcff4fcfd00304f0fdfc3f7fcfd
noncomputable def c2197tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2197tlll c2197tllr
noncomputable def c2197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccccfc33ff0cc0c333c0cff0330f0cc00333ccf8ff3e3c0f803320c3c83cf23f0f83033
noncomputable def c2197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c2197tll c2197tlr
noncomputable def c2197trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cff0f33f3cfff33fcccc3f333fcccf0f3
noncomputable def c2197trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cf00ffc03c000ffcfccfff3fffcc300f
noncomputable def c2197trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c2197trll c2197trlr
noncomputable def c2197trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3c3fcf3ff3cf3cfff33c33cffcf3fff0f0fc3cff0ffcc3cfc0fff03cf30f03c3ff0cf
noncomputable def c2197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15375) c2197trl c2197trr
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2197t⟩
theorem c2197tlll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlll.values = true := by
  decide +kernel
theorem c2197tllr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tllr.values = true := by
  decide +kernel
theorem c2197tll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2197tlll c2197tllr (by decide +kernel) c2197tlll_closed c2197tllr_closed
theorem c2197tlr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlr.values = true := by
  decide +kernel
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c2197tll c2197tlr (by decide +kernel) c2197tll_closed c2197tlr_closed
theorem c2197trll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trll.values = true := by
  decide +kernel
theorem c2197trlr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trlr.values = true := by
  decide +kernel
theorem c2197trl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c2197trll c2197trlr (by decide +kernel) c2197trll_closed c2197trlr_closed
theorem c2197trr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trr.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15375) c2197trl c2197trr (by decide +kernel) c2197trl_closed c2197trr_closed
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 12645435217
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff400c13c3f4fcfdffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf030cc0f0f0cf3cfc3e0c3c83cf23c0f8ff3e
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 12709435217
noncomputable def c2199tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03fcc3ff303cfc0fc30000c0f030fc0c3fc30
noncomputable def c2199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff4fcfd0fff4f0fdfffc000c10c3f43cfd
noncomputable def c2199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2199tll c2199tlr
noncomputable def c2199trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0f8f03e0f0f83cf2003c830f2033c8303e
noncomputable def c2199trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf03f3c0f0f3fcf80c3303ccc03cf
noncomputable def c2199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c2199trl c2199trr
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2199t⟩
theorem c2199tll_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tll.values = true := by
  decide +kernel
theorem c2199tlr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tlr.values = true := by
  decide +kernel
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2199tll c2199tlr (by decide +kernel) c2199tll_closed c2199tlr_closed
theorem c2199trl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trl.values = true := by
  decide +kernel
theorem c2199trr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trr.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c2199trl c2199trr (by decide +kernel) c2199trl_closed c2199trr_closed
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 12773435217
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffd00cc800c13c3f4fcfdffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c03f303fcc0f0f3fcf80c330f3c8f03e3f0f800f3
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 14117435237
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c133f7cfd3333ccc00c3c30c0300c1
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcf23ccbf3233cbc3e
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 14117435337
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fccf330fccfc3030c3c30ccc3033ff00033f3000c3c30f3c3c0c
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffffffbf3ef3f83ff3fc833233c8ffd33f7cfdfff7c3e
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 14117435437
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0f833233c83ff33f7cfc0307c3c00c3c3033f3cfd
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 14117435457
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c1f0f4cfc00c3c30f0f3cfc
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3e0cc8cf230f8cff
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 14117435477
noncomputable def c2205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3e0cc8cf20ffc0c133f4cfc00c3c30f3f3cfd
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2205t⟩
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  decide +kernel
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 14117435497
noncomputable def c2206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccf2f0f83fff3f40c133f4cfc00c3c30f3f0332
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2206t⟩
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  decide +kernel
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 14117435537
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff3fcbc3ef3f433233cbcfe
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 14117435577
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcffef0f83fefff833233f7cfdf3f0030f0c0cfc0304cf2
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 14117435597
noncomputable def c2209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3e0cc8cf20ffc0c133f4cfc00c3c30f3f3cfd
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2209t⟩
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  decide +kernel
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 15397435217
noncomputable def c2210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccf2f0f83ff33f7cfd00c3c300304332
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2210t⟩
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  decide +kernel
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 16677435237
noncomputable def c2211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc333c00cfc030f0ccfc0c0f0f0000c30030f00c3f0f0
noncomputable def c2211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320cff4f3fdfcff4f0fdf0304f0c1fc307f0fd
noncomputable def c2211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2211tll c2211tlr
noncomputable def c2211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f8f33efccf8f0fe3c0fbf03efccc830f2fc3c8333e
noncomputable def c2211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03ffc3fff3fffcf3ff3cffbf3fe0cffff3ff
noncomputable def c2211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2211trl c2211trr
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2211t⟩
theorem c2211tll_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tll.values = true := by
  decide +kernel
theorem c2211tlr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tlr.values = true := by
  decide +kernel
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2211tll c2211tlr (by decide +kernel) c2211tll_closed c2211tlr_closed
theorem c2211trl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211trl.values = true := by
  decide +kernel
theorem c2211trr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211trr.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2211trl c2211trr (by decide +kernel) c2211trl_closed c2211trr_closed
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 16677435257
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f700100c3c30f0300c1
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe0cc8cf2f0fbcfe
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 16677435277
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccbcfdc0c8c3203070c100c3c30f030cfd
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcfe0fff3fff3cbc3e3ccbf3233c8cfe
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 16677435337
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfe33cbc3ef3fbcfd0304cfd3030030f0c000cf030332
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 16677435357
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cfdf3f43320304c3d00c3c30f033c3d
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 16677435377
noncomputable def c2216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33f8c3ef0fbcfe0cc8cfdf3f7c0c00c3c300304cf2
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2216t⟩
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  decide +kernel
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 16677435397
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbcfdf0c80c100c3c30f030cfd
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3ff0f8cfef3fbc3f
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 16677435437
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83ff0cc8cfdf3f7c3c00c3c300304cf2
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 16677435457
noncomputable def c2219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfe30fbc3ef3f833233f7cfdf004030f0c3c3c0304cf2
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2219t⟩
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  decide +kernel
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 16677435477
noncomputable def c2220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33f8cf2f0fbcfef0c8cfdf3f7c3c00c3c300304332
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  decide +kernel
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 16677435537
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04cfd3ff3ffc0304cfcf3f03f000c3c30f0f03fc
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfe0cc8cf23fcbcfe
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 16677435557
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83ff0cc8cfdf3f7c3c00c3c300304cf2
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 16677435577
noncomputable def c2223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83ff0cc8cfdf3f7c3c00c3c300304cf2
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2223t⟩
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  decide +kernel
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 16677435597
noncomputable def c2224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33fbcfef3fccf2f3f43320304030f0c3c3c33f7c3e
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2224t⟩
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  decide +kernel
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 18021435217
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f2fcff403320cff4f0fdfc3f4f3fd3c307f0f000307f030000c3c0303c3c3f0c1
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fff03f3c3fff33e0ccf8f33efc00c33ff
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 18085435217
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f3f4c32f0c80c100c3c30c004cfd
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc03f0ffcff
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 18149435217
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320cc8cfdf3f40c100c3c30c307032
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff00fc3f33cbcf2f0f8cff
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 18213435217
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c304cfd00c3c300307cfd
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff00fc3ff0f8003c00ccff
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 18405435217
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfd0cc8c3d00c3c300307c3d
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff00cc3ff0fccff
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 18469435217
noncomputable def c2230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff00fc3ff3fcc3e0cc8cf233f4030f0c00c1f3f7c3e
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2230t⟩
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  decide +kernel
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 18533435217
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff30ffc3ff3ffc3e0cc8cf233f4030f0c00c1f3f7c03
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 18661435217
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 18725435217
noncomputable def c2233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbcfd0cc80c100c3c30f004cfd
noncomputable def c2233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc33f0ffcff
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2233t⟩
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tl.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tr.values = true := by
  decide +kernel
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 18789435217
noncomputable def c2234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fccf2f0c833233f4030f0c00c1f3f7c3e
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2234t⟩
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  decide +kernel
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 18853435217
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 19045435217
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 19173435217
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 20517435237
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f833ff3c3f403320c3c803cc03f30000c000c3f0300033000c1
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 20517435297
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1da000ea940768debaa50000000c804ed48075b643b52f5d6d90000572b2013b5201bd7600000eb95c00000bae57000000eb381c00000000600ed480001800000bace070ed4bd6f5d8
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6a6c37adf5da9b2deb7d70020f5d733c003bd759b7002001d733da9b00037d701dabae52b8003d72b69201da3ae52b8076800048e00000190e080006564382000e000da4800380759b7
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31857752741) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xbae475cbd7500eaf5bc037d72b5bd637ac0018000), (unpackWindows 4 3 5 0x1da76a40038000), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31857752741) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 20517435337
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f33ccc0f30f0cf03030cfc3000c0fc3ff0fcc0030f0c0330f3c0c0c
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfef0fbf3efff8cf2fff4332f3f40c10f04cfd3ff4ff2
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 20517435377
noncomputable def c2241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fd3cff7ffccfcf300fcc00307fff0fc033f0f0000c3f030fcfc3f0cc
noncomputable def c2241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffcf3fe3fcf8f0fe3fff83ff23c0f830f200cc80f320cfc8f33e
noncomputable def c2241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2241tl c2241tr
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2241t⟩
theorem c2241tl_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241tl.values = true := by
  decide +kernel
theorem c2241tr_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241tr.values = true := by
  decide +kernel
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2241tl c2241tr (by decide +kernel) c2241tl_closed c2241tr_closed
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 20517435437
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff3fcbc3ef3f433233cbcfe
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 20517435457
noncomputable def c2243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd0f07c010307c3d3ff3cfc0ff03f000c3c30f0f3ffc
noncomputable def c2243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0ffcc3ef0f8cf2fff43323fcbcfe
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2243t⟩
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  decide +kernel
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 20517435477
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00c10f07cfc0ff03f000c3c30f0f0ffc
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfe0cc8cf23fcbcfe
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 20517435497
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff00cc830f23c0f800c1000c3f03003ff0f0fd
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 20517435537
noncomputable def c2246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff3fcbc3ef3f433233cbcfe
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2246t⟩
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  decide +kernel
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 20517435557
noncomputable def c2247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd3cff7fffc003040fc1fc3f3f3fc000c3f030fc0f00ffc
noncomputable def c2247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffcf0fe3cff8fffe0cfc83ff200cc80f320c3c8f03e
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2247t⟩
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tl.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tr.values = true := by
  decide +kernel
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 20517435577
noncomputable def c2248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40c13ff3ffc0f04cfcf3f03f000c3c30f0f03fc
noncomputable def c2248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffccfef3f8ff233c83f2f0f83fe
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2248t⟩
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  decide +kernel
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 21925435217
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc30cffc03320c3c8f03e3c3f403fd000c3f030003040ffd
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 22181435217
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd003040cc13c3f7f3f0000c3f03003cc3fff0
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc0fc30cffcf03e00cc830f20f3c8ff3e
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 22373435217
noncomputable def c2251tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd3fff400c13c3f4fcfdffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2251tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc0c0303c0c0fc33f0f8ff3e0c3c83cf23c0f80003
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2251t⟩
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tl.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tr.values = true := by
  decide +kernel
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 22693435217
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc30f23c0f80ff33c3f40ffd000c3f030003040332
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 23013435217
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc30f23c0f80ff33c3f40ffd000c3f030003040332
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 23077435237
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc800c1c0304f0fd3033033cc000c3f030c003333cc
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ffc3ff8cffe0cffcf03e30cc830f2cc3c80ffe
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 23077435277
noncomputable def c2255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3323c0cbf032300c8f0fdfc3f73032fcf3333cc3cf33300c000c3f0300cf3000c1
noncomputable def c2255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff0cffcfffeffffb33ff0fff8cffef3ffbc0fe3c0f8c0fe03ffb3ffe
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2255t⟩
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tl.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tr.values = true := by
  decide +kernel
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 23077435337
noncomputable def c2256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03000c3033cf000c3c30fcc3ff0
noncomputable def c2256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7fcc0307ccc3c33f0c3330fcc
noncomputable def c2256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2256tll c2256tlr
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcffef3f83fefffbf3e3fcbc3e33c8ffdfff43320fc8cfe
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2256t⟩
theorem c2256tll_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tll.values = true := by
  decide +kernel
theorem c2256tlr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tlr.values = true := by
  decide +kernel
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2256tll c2256tlr (by decide +kernel) c2256tll_closed c2256tlr_closed
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 23077435397
noncomputable def c2257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c2257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbffd0cc80f233f7cfd3f33fcc0304ffd
noncomputable def c2257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2257tll c2257tlr
noncomputable def c2257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8cfef3f83fe3cfbf3e3fc8c3ef0f80fe
noncomputable def c2257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcfc3ff3ffc33f00fcc3ff0fcf3f
noncomputable def c2257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2257trl c2257trr
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2257t⟩
theorem c2257tll_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tll.values = true := by
  decide +kernel
theorem c2257tlr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tlr.values = true := by
  decide +kernel
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2257tll c2257tlr (by decide +kernel) c2257tll_closed c2257tlr_closed
theorem c2257trl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trl.values = true := by
  decide +kernel
theorem c2257trr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trr.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2257trl c2257trr (by decide +kernel) c2257trl_closed c2257trr_closed
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 23077435437
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ccbffc0304cfd33f3cfc00c3c30f0f0ffc
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0fc8ff2f0f83fe
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 23077435457
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff433233f40c1f0f7cfdfff3cfc3ff3c3c00c3c3033f3c01
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffffe33fc3ff0ff8cfef3f8c3e0fc8ff2f0f8ffe
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 23077435477
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83320304cfdf3f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0fc8ff2f0f83fe
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 23077435537
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40c13ff3ffc0f04cfcf3f03f000c3c30f0f03fc
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffccfef3f8ff233c83f2f0f83fe
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 23077435577
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ccbffc0304cfd33f3cfc00c3c30f0f0ffc
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0fc8ff2f0f83fe
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 23077435597
noncomputable def c2263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8cf20304cfdf3f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c2263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ff8cfe3fcbc3ef3fbffe
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2263t⟩
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tl.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tr.values = true := by
  decide +kernel
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 24485435217
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff0c3c8f03e03f0c03fd03ff400c1000c3f0303c3f40332
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 24613435217
noncomputable def c2265t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff03ffcf03e03f0c03ff3c3f40332000c3f0300030430f2
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2265t⟩
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265t.values = true := by
  decide +kernel
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 24741435217
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffd003040cc13c3f7f3f0000c3f03003cc3fff0
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffcff3e0c3c83cf23c0f80fc3
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 24933435217
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffd00cc800c13c3f4fcfdffcc3f3f0000c3f030ff0c3fff0
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc0f0303f0c33ff3fcf800030f3c8f03e3f0f80c03
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 25125435217
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff0c3c8f03e03fcc33fd0fff400c1000c3f0303c3f40332
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 25253435217
noncomputable def c2269t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffcf03e03fcc33ff3c3f40332000c3f0300030430f2
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2269t⟩
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269t.values = true := by
  decide +kernel
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 25573435217
noncomputable def c2270t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf03e03fcc33ff3c3f40332000c3f0300030430f2
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2270t⟩
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270t.values = true := by
  decide +kernel
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 40483217
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3e33c8c3e0304030f004332
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 110883237
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbcc10ccb33203070c100c3030c030cc1
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc30cfb33e33cbcf2f0f8f3e
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 110883257
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320ccb032f30403230c80c1c30700c00c30300004cc1
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cfbf3ef00fc3e0cf8cf23ccbf32f3cb33e
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 110883277
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb33200c8c32f0cb0c1330700c00c30300307cc1
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc03f0f833efcc8cf2f3cb33e
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 110883297
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbcc10ccb33203070c100c3030c030cc1
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c003f00ccc3ccf8f3ef3cbc3e0cfbf3e
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 110891337
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340c13307cc1f0c000c00c303030c300c
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc3f0f833ef33433233c8f3e
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 110899337
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3040010307c3000c303030c300c
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3340cdf30400dc0370cd
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2277tll c2277tlr
noncomputable def c2277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330cf3e0cfb33efcfbcf2fcc8cf2ccc8c32f0c83323ccbc3e
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  decide +kernel
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 110907337
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332f334332c337cc10334ccdc30700c0304c3000c3030f0c0cc1
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3300cf3efcfbc030cfb03ef0fbcf2fcc8cf200fb33e
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 110931337
noncomputable def c2279tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00cf33c0000cfccc3c3303ccc3c0f03f0c00c30f30c0f030000c3c030fc0c3fc30
noncomputable def c2279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc1f0333cccc3cc33c30c0cc33f30cff0303c0c3f0300c0c3c033f00cf3030030c
noncomputable def c2279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2279tll c2279tlr
noncomputable def c2279trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03e0c3c83cf2ff3343ccd3f33403323c337f3c10c337fcc1fc304fcc13cf07f0cd
noncomputable def c2279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3c3ff30cf3c3fc30ff3033c30cfcc3fc00cff3effcfbf33e0ccf8f33e0fcfbfc03
noncomputable def c2279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c2279trl c2279trr
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xfcf0c0), c2279t⟩
theorem c2279tll_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tll.values = true := by
  decide +kernel
theorem c2279tlr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tlr.values = true := by
  decide +kernel
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2279tll c2279tlr (by decide +kernel) c2279tll_closed c2279tlr_closed
theorem c2279trl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279trl.values = true := by
  decide +kernel
theorem c2279trr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279trr.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c2279trl c2279trr (by decide +kernel) c2279trl_closed c2279trr_closed
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 110939337
noncomputable def c2280tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3303f0c3fc30f0cc3f030000c3c0303c0c3cc30
noncomputable def c2280tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc01f0333cccc00007cc0cf03c3ccf0f0033c30c
noncomputable def c2280tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c2280tlll c2280tllr
noncomputable def c2280tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00dfcf04000d0c037fcc13c307f0c13f304f3c1
noncomputable def c2280tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc34330d3cc37fc0d030343c0d3f034030d
noncomputable def c2280tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2280tlrl c2280tlrr
noncomputable def c2280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2280tll c2280tlr
noncomputable def c2280trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032000c830323c0c8fccd3c337f0cd0f337fccd
noncomputable def c2280trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf20c3cbf0f20f3c8f3323f0cbfc3200ccbf332
noncomputable def c2280trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c2280trll c2280trlr
noncomputable def c2280trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3efccf83f3e3fcf8333efc0f8fc3eff0f8f33e
noncomputable def c2280trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0ffcc33cf0ff0c3ff00ff3033c30cfcc3
noncomputable def c2280trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c2280trrl c2280trrr
noncomputable def c2280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2280trl c2280trr
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xfcf0c0), c2280t⟩
theorem c2280tlll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlll.values = true := by
  decide +kernel
theorem c2280tllr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tllr.values = true := by
  decide +kernel
theorem c2280tll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c2280tlll c2280tllr (by decide +kernel) c2280tlll_closed c2280tllr_closed
theorem c2280tlrl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlrl.values = true := by
  decide +kernel
theorem c2280tlrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlrr.values = true := by
  decide +kernel
theorem c2280tlr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2280tlrl c2280tlrr (by decide +kernel) c2280tlrl_closed c2280tlrr_closed
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2280tll c2280tlr (by decide +kernel) c2280tll_closed c2280tlr_closed
theorem c2280trll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trll.values = true := by
  decide +kernel
theorem c2280trlr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trlr.values = true := by
  decide +kernel
theorem c2280trl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c2280trll c2280trlr (by decide +kernel) c2280trll_closed c2280trlr_closed
theorem c2280trrl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrl.values = true := by
  decide +kernel
theorem c2280trrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrr.values = true := by
  decide +kernel
theorem c2280trr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c2280trrl c2280trrr (by decide +kernel) c2280trrl_closed c2280trrr_closed
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2280trl c2280trr (by decide +kernel) c2280trl_closed c2280trr_closed
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 110947337
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334cc1f3040cdf0c300c00c303030c00c1
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcfbc03330c33e0cc8cf2f0f8f3e
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 110971337
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f304c0cf0300c1f0c000c00c303030c300c
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc0333cbc3e33f7cfd0cc833e
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 110979337
noncomputable def c2283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd3307cc130f700cf004c3000c3030f0c00c1
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc0330fbc3ef3f433233c833e
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2283t⟩
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 110987337
noncomputable def c2284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cc1f3040fdf0c300c00c303030c00c1
noncomputable def c2284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc3f0f833e0cc8cf230f8f3e
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2284t⟩
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  decide +kernel
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 111011337
noncomputable def c2285tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0fc30ff0c3c330fc0c00c30000c3c0303c0c3cc30
noncomputable def c2285tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33c3c3f0f3fc3ff3003cc3cf303fcc3c0f0
noncomputable def c2285tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c2285tlll c2285tllr
noncomputable def c2285tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30fc0cff033c30c03033cc0c0c030f00cfc0303c0c
noncomputable def c2285tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cc00f33c3cc0cf33c0cc0fc30ff0cffc33cccc
noncomputable def c2285tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249612) c2285tlrl c2285tlrr
noncomputable def c2285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245772) c2285tll c2285tlr
noncomputable def c2285trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff07fcc13cf07f3c1fc3040cc1f3f3000c13c304fcc1
noncomputable def c2285trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf2ff3f403320c3c83cfd0c3f4f0fdfc3f4fcfd
noncomputable def c2285trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262081) c2285trll c2285trlr
noncomputable def c2285trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc033fcfbff3efc00ff33e3f0f8333e3ccf83f3e
noncomputable def c2285trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc33cf0ff3c33ff0cfcc3ffc0cf0c3fc30ffcc3
noncomputable def c2285trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258819) c2285trrl c2285trrr
noncomputable def c2285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2285trl c2285trr
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2285t⟩
theorem c2285tlll_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tlll.values = true := by
  decide +kernel
theorem c2285tllr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tllr.values = true := by
  decide +kernel
theorem c2285tll_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c2285tlll c2285tllr (by decide +kernel) c2285tlll_closed c2285tllr_closed
theorem c2285tlrl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tlrl.values = true := by
  decide +kernel
theorem c2285tlrr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tlrr.values = true := by
  decide +kernel
theorem c2285tlr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249612) c2285tlrl c2285tlrr (by decide +kernel) c2285tlrl_closed c2285tlrr_closed
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245772) c2285tll c2285tlr (by decide +kernel) c2285tll_closed c2285tlr_closed
theorem c2285trll_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285trll.values = true := by
  decide +kernel
theorem c2285trlr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285trlr.values = true := by
  decide +kernel
theorem c2285trl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262081) c2285trll c2285trlr (by decide +kernel) c2285trll_closed c2285trlr_closed
theorem c2285trrl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285trrl.values = true := by
  decide +kernel
theorem c2285trrr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285trrr.values = true := by
  decide +kernel
theorem c2285trr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258819) c2285trrl c2285trrr (by decide +kernel) c2285trrl_closed c2285trrr_closed
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2285trl c2285trr (by decide +kernel) c2285trl_closed c2285trr_closed
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 110883357
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cc1f3043323007c0100c3030c0300c1
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330cf3e30fbc3e0cfbf3e
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 110883377
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcc130c80c100c3030c030cc1
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cf3e33cbc3e0cfbf3e
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 110883397
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330ff3e0cf8f3e300ccf2f3043320304030c0c300c3307c3e
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 110891437
noncomputable def c2289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343323307cc1033703c0304c3000c303000f30c1
noncomputable def c2289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cfbf3ef00fc3e0cf8cf23ccbf32f3cb33e
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2289t⟩
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tl.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tr.values = true := by
  decide +kernel
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 110899437
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3200cb0320337cc100370cdc3040010304c3000c3030c0f0cc1
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fcfb33e3cfbc03f0f8cf2f3c8f320ccb332fcc833e
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 110907437
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccb0cdf3040cd0cc80c1c304c3000c3030c0f0cc1
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3fcf8c03f00c33eccf803e33cbcf2f0f8f3e
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2292M : Machine 4 := unpackMachine4 110931437
noncomputable def c2292tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c330f003cc0ff30ffcc3f0303ccc33030000c3c0303c0c3f330
noncomputable def c2292tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cffc333f03cfc3f3f03f3c3fcf0fc3c03cf0cf3c033f0
noncomputable def c2292tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c2292tlll c2292tllr
noncomputable def c2292tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf00f3c0ccf3333c3ccf3f03c00cf3303cfffc3c03c3c0f3c33c
noncomputable def c2292tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cfc3f3f0f0fcfc3f3ccfcffcf3c0fc0fcf33f3c3fcf330fc
noncomputable def c2292tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249660) c2292tlrl c2292tlrr
noncomputable def c2292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2292tll c2292tlr
noncomputable def c2292trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3040cc1ffff000c13c307cffccfff0f3fcf0ff333fcfcff0fffc
noncomputable def c2292trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cd0cf34fccdff33403cdfc3343ccd0c33730cd3c3373ccd
noncomputable def c2292trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2292trll c2292trlr
noncomputable def c2292trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c8f03efff3403320c3c83fcdcff340fcd3cf37f3cdf3f34ffcd
noncomputable def c2292trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c3fff0ff0c33f30ffcc33fcfbf003cccf8f33efccf8f0c3
noncomputable def c2292trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c2292trrl c2292trrr
noncomputable def c2292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c2292trl c2292trr
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261372) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3f00), c2292t⟩
theorem c2292tlll_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tlll.values = true := by
  decide +kernel
theorem c2292tllr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tllr.values = true := by
  decide +kernel
theorem c2292tll_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c2292tlll c2292tllr (by decide +kernel) c2292tlll_closed c2292tllr_closed
theorem c2292tlrl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tlrl.values = true := by
  decide +kernel
theorem c2292tlrr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tlrr.values = true := by
  decide +kernel
theorem c2292tlr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249660) c2292tlrl c2292tlrr (by decide +kernel) c2292tlrl_closed c2292tlrr_closed
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2292tll c2292tlr (by decide +kernel) c2292tll_closed c2292tlr_closed
theorem c2292trll_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292trll.values = true := by
  decide +kernel
theorem c2292trlr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292trlr.values = true := by
  decide +kernel
theorem c2292trl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2292trll c2292trlr (by decide +kernel) c2292trll_closed c2292trlr_closed
theorem c2292trrl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292trrl.values = true := by
  decide +kernel
theorem c2292trrr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292trrr.values = true := by
  decide +kernel
theorem c2292trr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c2292trrl c2292trrr (by decide +kernel) c2292trrl_closed c2292trrr_closed
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c2292trl c2292trr (by decide +kernel) c2292trl_closed c2292trr_closed
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261372) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 110939437
noncomputable def c2293tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8de4000eae16b5806eab892d6000eae2379000058c5ad6000eae2f258003ab892d60001632f2580001805ad600016316b58000180000000006022d4000018092d60000602f25800058c
noncomputable def c2293tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24b5d5ceab8bc97573aae237939ceab892d6e73aae2f25b9ceab85ad7573aae2f258dceab88de4373aae16b58dceab8bc9601baae2379006eab892d6373aae16b5b9ceab8
noncomputable def c2293tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522622651064) c2293tllll c2293tlllr
noncomputable def c2293tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ad601d6ae24b58075ab8bc975abaae16b5d6aeab892d75abaae237956aeab8bc96eabaae16b5baaeab892d6eabaae2f258eaeab85ad63abaae24b58eaeab88de43abaae23793aaeab8
noncomputable def c2293tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f25d5d5ab88de55756ae16b5d5d5ab8bc96e756ae237939d5ab892d75756ae23790dd5ab85ad6e756ae24b58dd5ab88de401d6ae16b58dd5ab8bc963756ae24b5b9d5ab8
noncomputable def c2293tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239882218168) c2293tllrl c2293tllrr
noncomputable def c2293tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437752351416) c2293tlll c2293tllr
noncomputable def c2293tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x92d6000d752f2580035d48de55ad6ae24b5d6b5ab8bc975ad6ae16b580035d48de4ead6ae24b5bab5ab8bc96ead6ae23790eb5ab892d63ad6ae2f258eb5ab85ad6ead6ae16b5d6b5ab8
noncomputable def c2293tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x237939ce5d45ad757397524b5b9ce5d48de437397516b5b9ce5d4bc96e7397516b58dce5d492d63739752f25806e5d45ad601b97524b5806e5d48de401b9752f258dce5d4
noncomputable def c2293tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437662389716) c2293tlrll c2293tlrlr
noncomputable def c2293tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc975ab975237956ae5d45ad75ab9752f25baae5d48de4eab97524b5d6ae5d45ad6eab9752f258eae5d48de43ab97516b58eae5d4bc97573975237955ce5d492d63ab97524b5baae5d4
noncomputable def c2293tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16b5d5d55d492d75755752f25b9d55d45ad6e7557524b5b9d55d48de4e7557524b58dd55d4bc96375575237900755d492d601d5752f2580755d45ad637557523790dd55d4
noncomputable def c2293tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560550004180) c2293tlrrl c2293tlrrr
noncomputable def c2293tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522712171988) c2293tlrl c2293tlrr
noncomputable def c2293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560564947640) c2293tll c2293tlr
noncomputable def c2293trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8de55ad5750000000320192d75ad57523793ab55d45ad75ad5752f25d6b55d492d6ead57523790eb55d45ad6ead57524b58eb55d48de557557516b58eb55d4bc963ad5752f25bab55d4
noncomputable def c2293trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23790dce72d5ad6e739cb64b58dce72d8de401b9cb56b58dce72dbc963739cb56b5806e72d92d601b9cb6f25800372d5ad6000dcb64b5800372d8de4000dcb6f25806e72d
noncomputable def c2293trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036831964193) c2293trlll c2293trllr
noncomputable def c2293trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc96eab9cb63793aae72d5ad6eab9cb6f258eae72d8de43ab9cb64b5baae72d5ad63ab9cb6f25d5ce72d8de55739cb56b5d5ce72dbc96e739cb637939ce72d92d75739cb64b58eae72d
noncomputable def c2293trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16b5b9d572d92d6e755cb6f258dd572d5ad63755cb64b58dd572d8de43755cb64b5807572dbc9601d5cb637956ae72d92d75ab9cb6f25d6ae72d5ad601d5cb6379007572d
noncomputable def c2293trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560640415533) c2293trlrl c2293trlrr
noncomputable def c2293trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522682812205) c2293trll c2293trlr
noncomputable def c2293trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8de4ead5cb56b5d6b572d92d6ead5cb63790eb572d5ad6ead5cb6f25bab572d92d63ad5cb637955d572d5ad63ad5cb64b5d5d572d8de4e755cb56b5d5d572dbc975755cb6f258eb572d
noncomputable def c2293trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1bb9d5c493c6f5757124f1b8075c493c6eeabb124f1bd6aec493c6e3757124f1bb9cec493c6f573b124f1b806ec49bc975ad5cb637956b572d3c6e373b124f1b8eaec49
noncomputable def c2293trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522713118509) c2293trrll c2293trrlr
noncomputable def c2293trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c5a000100cf1b800396301e2eae2f78078d5d8bde01e23ae2f78078d6b8bde01e23762f78003800389201e201e2ed800000643823c6eead7124f1bd6b5c4901e20001a38078b9d8bde
noncomputable def c2293trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1bbab59633c6f5ad658cf1bd5d59633c6e375658cf1bb9d59633c6e3ad658cf1bbaae9633c6f5aba58cf1bd5ce9633c6e373a58cf1bb9ce9633c6e3aba58cf1b8075963
noncomputable def c2293trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038174579043) c2293trrrl c2293trrrr
noncomputable def c2293trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038189550665) c2293trrl c2293trrr
noncomputable def c2293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239942379309) c2293trl c2293trr
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239971739092) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xad6aead475ad5d573aa375403ad6ae755c3abaae739ce1b9c01b80018000), (unpackWindows 9 3 5 0x1e378de403c4f16de4b92d6b5ac0038000), c2293t⟩
theorem c2293tllll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tllll.values = true := by
  decide +kernel
theorem c2293tlllr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlllr.values = true := by
  decide +kernel
theorem c2293tlll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522622651064) c2293tllll c2293tlllr (by decide +kernel) c2293tllll_closed c2293tlllr_closed
theorem c2293tllrl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tllrl.values = true := by
  decide +kernel
theorem c2293tllrr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tllrr.values = true := by
  decide +kernel
theorem c2293tllr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239882218168) c2293tllrl c2293tllrr (by decide +kernel) c2293tllrl_closed c2293tllrr_closed
theorem c2293tll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437752351416) c2293tlll c2293tllr (by decide +kernel) c2293tlll_closed c2293tllr_closed
theorem c2293tlrll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlrll.values = true := by
  decide +kernel
theorem c2293tlrlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlrlr.values = true := by
  decide +kernel
theorem c2293tlrl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437662389716) c2293tlrll c2293tlrlr (by decide +kernel) c2293tlrll_closed c2293tlrlr_closed
theorem c2293tlrrl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlrrl.values = true := by
  decide +kernel
theorem c2293tlrrr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlrrr.values = true := by
  decide +kernel
theorem c2293tlrr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560550004180) c2293tlrrl c2293tlrrr (by decide +kernel) c2293tlrrl_closed c2293tlrrr_closed
theorem c2293tlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522712171988) c2293tlrl c2293tlrr (by decide +kernel) c2293tlrl_closed c2293tlrr_closed
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560564947640) c2293tll c2293tlr (by decide +kernel) c2293tll_closed c2293tlr_closed
theorem c2293trlll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trlll.values = true := by
  decide +kernel
theorem c2293trllr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trllr.values = true := by
  decide +kernel
theorem c2293trll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036831964193) c2293trlll c2293trllr (by decide +kernel) c2293trlll_closed c2293trllr_closed
theorem c2293trlrl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trlrl.values = true := by
  decide +kernel
theorem c2293trlrr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trlrr.values = true := by
  decide +kernel
theorem c2293trlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560640415533) c2293trlrl c2293trlrr (by decide +kernel) c2293trlrl_closed c2293trlrr_closed
theorem c2293trl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522682812205) c2293trll c2293trlr (by decide +kernel) c2293trll_closed c2293trlr_closed
theorem c2293trrll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trrll.values = true := by
  decide +kernel
theorem c2293trrlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trrlr.values = true := by
  decide +kernel
theorem c2293trrl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522713118509) c2293trrll c2293trrlr (by decide +kernel) c2293trrll_closed c2293trrlr_closed
theorem c2293trrrl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trrrl.values = true := by
  decide +kernel
theorem c2293trrrr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trrrr.values = true := by
  decide +kernel
theorem c2293trrr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038174579043) c2293trrrl c2293trrrr (by decide +kernel) c2293trrrl_closed c2293trrrr_closed
theorem c2293trr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038189550665) c2293trrl c2293trrr (by decide +kernel) c2293trrl_closed c2293trrr_closed
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239942379309) c2293trl c2293trr (by decide +kernel) c2293trl_closed c2293trr_closed
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239971739092) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 110947437
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f3040cdc3340c1c304c3000c3030c0f0cc1
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc03f0f833efcc8cf2f3cb33e
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 110971437
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf3070c133040fdf0f303c30f0c3000c3030f0c00c1
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fcfb33e3cfbc03f0f8cf2f3c8f320ccb332fcc833e
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 110979437
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0cc8c3d3307cc103f7c010304c3000c3030c0f30c1
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30ff3eccf8f3ef00cc3ef0f8cf23ccbf32f3c833e
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 110987437
noncomputable def c2297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f3040fdc3f40c1c304c3000c3030c0f0cc1
noncomputable def c2297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cfbf3ef00fc3e0cfbcf2fcc8cf230fb33e
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2297t⟩
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tl.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tr.values = true := by
  decide +kernel
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 111011437
noncomputable def c2298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f3f3f0f00f3f030000c3c030cc0c0f3f0
noncomputable def c2298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff03ffc3fff3f3fcfc3f033fc3cff00ffc
noncomputable def c2298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c2298tll c2298tlr
noncomputable def c2298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff43ffd3fff4f0fd3c307f0c1f03f7f0fd
noncomputable def c2298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30ff0033c30cf33e0c3c8f03e0ccfbf33e
noncomputable def c2298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2298trl c2298trr
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2298t⟩
theorem c2298tll_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tll.values = true := by
  decide +kernel
theorem c2298tlr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tlr.values = true := by
  decide +kernel
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c2298tll c2298tlr (by decide +kernel) c2298tll_closed c2298tlr_closed
theorem c2298trl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trl.values = true := by
  decide +kernel
theorem c2298trr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trr.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2298trl c2298trr (by decide +kernel) c2298trl_closed c2298trr_closed
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 111019437
noncomputable def c2299tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a000eaf2379006fabcbcaa000eaf2b5a800058c8de4000eaf255a8003abcbcaa0001632b5580001808de40001632f258000180000000006022d400001809556000060255a800058c
noncomputable def c2299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf168003c218de4000deb6b5abdefabcbcaaf7beaf255abdefabc0000000c80655a8defabcad6a37beaf23790defabc956a01beaf2b5a806fabcbcaa37beaf23793defabc
noncomputable def c2299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3241224370876) c2299tll c2299tlr
noncomputable def c2299trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a37bdf563793def7d5bcaa37bdf56b5a806f7d58de437bdf5655a8def7d5bcaa01bdf54f1bbdefc498de401bdf54f1b806fc49956a000deb6b5a80037ad3c6e37bf12655a806f7d5
noncomputable def c2299trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1b8def9633c6ef7be58cf1b800396301e2f7e2f78f1680004033c6e01be58c003800389201e201e2ed80000064382956af7bdf56b5abdef7d501e20001a380788df8bde
noncomputable def c2299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3241288857557) c2299trl c2299trr
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3241223927725) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3def1bde01bc0018000), (unpackWindows 9 3 5 0x1e37ad6b2ad6f2ac6f201e278b40038000), c2299t⟩
theorem c2299tll_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tll.values = true := by
  decide +kernel
theorem c2299tlr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tlr.values = true := by
  decide +kernel
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3241224370876) c2299tll c2299tlr (by decide +kernel) c2299tll_closed c2299tlr_closed
theorem c2299trl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trl.values = true := by
  decide +kernel
theorem c2299trr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trr.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3241288857557) c2299trl c2299trr (by decide +kernel) c2299trl_closed c2299trr_closed
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3241223927725) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 110883457
noncomputable def c2300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f304332ccc80c1c30703c00c30303004cc1
noncomputable def c2300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3fcf8c03f00c33eccfb03ef3c803ef0f8f3e
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2300t⟩
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tl.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tr.values = true := by
  decide +kernel
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 110883477
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccbcc130cbc3203070c100c3030c0f0cc1
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc03f0f833efcc8cf2f3cb33e
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 110883497
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbcc10ccb33203070c100c3030c0f0cc1
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc3ccf8f3ef3cbc3e0cfbf3e
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 110899537
noncomputable def c2303tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3040010307cf000c303033c303c
noncomputable def c2303tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f370cdf30400d03343cd
noncomputable def c2303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2303tll c2303tlr
noncomputable def c2303trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fcc8332c0c8c32f0cb332
noncomputable def c2303trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cf3ef0f833eccfbf3e
noncomputable def c2303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2303trl c2303trr
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2303t⟩
theorem c2303tll_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tll.values = true := by
  decide +kernel
theorem c2303tlr_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tlr.values = true := by
  decide +kernel
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2303tll c2303tlr (by decide +kernel) c2303tll_closed c2303tlr_closed
theorem c2303trl_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303trl.values = true := by
  decide +kernel
theorem c2303trr_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303trr.values = true := by
  decide +kernel
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2303trl c2303trr (by decide +kernel) c2303trl_closed c2303trr_closed
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 110979537
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd3307cc1f0f703cf004cf000c3030f3c00c1
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cfbf3ef00cc3ef0f83323ff7ffd33c833e
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 110883557
noncomputable def c2305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc33cfbc3e0cfbf3e0cc8cc1f30703c00c30300304cf2
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2305t⟩
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  decide +kernel
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 110883577
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330cf3ef0f833efcf8cf2f3043320304030c0c303c3307cf2
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 110883597
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc33cfbc3e0cfbf3e0cc8cc1f30703c00c30300304cf2
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 174883217
noncomputable def c2308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030cc8cf2f0f8c3200c30010307c32
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2308t⟩
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  decide +kernel
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 238883217
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0333c8f32fccbcf20cc8c32f0cb0c100c00c1c0cb332
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 302883217
noncomputable def c2310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00fc3e33cbcf2000f3323ccb0c100c00c10ccbf32
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2310t⟩
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  decide +kernel
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2312M : Machine 4 := unpackMachine4 11950883237
noncomputable def c2312tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333f03033c0c03c30f000c3030ccc03f0
noncomputable def c2312tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23f07fc10ccbcc1fc300c133043c1
noncomputable def c2312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2312tll c2312tlr
noncomputable def c2312trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c003f00ff03fcfbcfef0f833e3cfbffe
noncomputable def c2312trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f3f0ffc3003fc0f
noncomputable def c2312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2312trl c2312trr
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2312t⟩
theorem c2312tll_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tll.values = true := by
  decide +kernel
theorem c2312tlr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tlr.values = true := by
  decide +kernel
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2312tll c2312tlr (by decide +kernel) c2312tll_closed c2312tlr_closed
theorem c2312trl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312trl.values = true := by
  decide +kernel
theorem c2312trr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312trr.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2312trl c2312trr (by decide +kernel) c2312trl_closed c2312trr_closed
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2314M : Machine 4 := unpackMachine4 24750883237
noncomputable def c2314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0303f0cfc0c0cccc00f000c30300cc30f0
noncomputable def c2314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8fc1ff043323307cc13c33f0c03043c1
noncomputable def c2314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2314tll c2314tlr
noncomputable def c2314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc03fc0ccc3fcfbcfef0f833e3cfbffe
noncomputable def c2314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3f0ffc3f0fccff
noncomputable def c2314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2314trl c2314trr
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2314t⟩
theorem c2314tll_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tll.values = true := by
  decide +kernel
theorem c2314tlr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tlr.values = true := by
  decide +kernel
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2314tll c2314tlr (by decide +kernel) c2314tll_closed c2314tlr_closed
theorem c2314trl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314trl.values = true := by
  decide +kernel
theorem c2314trr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314trr.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2314trl c2314trr (by decide +kernel) c2314trl_closed c2314trr_closed
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 430883257
noncomputable def c2315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fc320cc8cf2c0040c100c0c0cf030c32
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2315t⟩
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  decide +kernel
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 430883277
noncomputable def c2316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fcf2f0fbf32ccc8f3233cbc32c0c8c3203040303033c0cc304332
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2316t⟩
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  decide +kernel
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 430891297
noncomputable def c2317tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c2317tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdfc300c10c3330c3c330c1
noncomputable def c2317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2317tll c2317tlr
noncomputable def c2317trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cfbcf2f0f833e3ccbf32f334332ccc8cf2
noncomputable def c2317trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc30c0f303000f003f00ff03
noncomputable def c2317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2317trl c2317trr
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2317t⟩
theorem c2317tll_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tll.values = true := by
  decide +kernel
theorem c2317tlr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tlr.values = true := by
  decide +kernel
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2317tll c2317tlr (by decide +kernel) c2317tll_closed c2317tlr_closed
theorem c2317trl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317trl.values = true := by
  decide +kernel
theorem c2317trr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317trr.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2317trl c2317trr (by decide +kernel) c2317trl_closed c2317trr_closed
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 430899297
noncomputable def c2318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd333700dc30400d0337c0c0007c3000c0c3030300c1
noncomputable def c2318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00fcf2fcc8cf2f0f8332ccc8c3200cb032f0c8f32
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2318t⟩
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tl.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tr.values = true := by
  decide +kernel
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 430907297
noncomputable def c2319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c2319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337cc103370cd03070c1cc30f0cfc30cc1
noncomputable def c2319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2319tll c2319tlr
noncomputable def c2319trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfbf3ef0f833eccfbcf200fbf32ccc8f3233cb03e
noncomputable def c2319trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff03030f0c30c0f303c00cc03f00cf03
noncomputable def c2319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c2319trl c2319trr
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2319t⟩
theorem c2319tll_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tll.values = true := by
  decide +kernel
theorem c2319tlr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tlr.values = true := by
  decide +kernel
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2319tll c2319tlr (by decide +kernel) c2319tll_closed c2319tlr_closed
theorem c2319trl_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319trl.values = true := by
  decide +kernel
theorem c2319trr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319trr.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c2319trl c2319trr (by decide +kernel) c2319trl_closed c2319trr_closed
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 430931297
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10334f0cf03030cfc30f30fcc3c3000c0c300cc0c0c
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30fcc3cc0ff03030ff3ec00ccf2f334332f0fbc03
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 430939297
noncomputable def c2321tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c30f3000c0c30f0c3f30
noncomputable def c2321tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d0c040c10037c0d
noncomputable def c2321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c2321tll c2321tlr
noncomputable def c2321trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc8f32fcc8c323337ccd00cbc32
noncomputable def c2321trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03c30fc03f0fbf3ec00f303
noncomputable def c2321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2321trl c2321trr
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2321t⟩
theorem c2321tll_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tll.values = true := by
  decide +kernel
theorem c2321tlr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tlr.values = true := by
  decide +kernel
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c2321tll c2321tlr (by decide +kernel) c2321tll_closed c2321tlr_closed
theorem c2321trl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321trl.values = true := by
  decide +kernel
theorem c2321trr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321trr.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2321trl c2321trr (by decide +kernel) c2321trl_closed c2321trr_closed
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 430947297
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccdfc3030c3c300c13030f30fcc3c3000c0c300cc3c0c
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3030f303fc0f0c3c00cf3efcfbc3e0cc8cf20cfbc03
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 430971297
noncomputable def c2323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0333cbcfd0ccbc3e03f7c0c0307c3000c0c303030cfd
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2323t⟩
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  decide +kernel
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 430979297
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0040c130f4c0c00c0c30f0c3c0c
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3ec00ccf233f7cfd0cc8c3e
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 430987297
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0fb00333cbcfd0cc8c3e03f7c0c0307c3000c0c303030cfd
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 430883337
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030cc8cf2f0fbc0c00c000c30300c1
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 430891357
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03400d3034cc100040c1f304f0cf03030cccc0030c0c03303033f0c
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fc0ccc3fcf833e3cfbc03f3cbf3233c833230cbc323ccbc3e
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 430899357
noncomputable def c2328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccf2f0fbc3200c8c320cc8c0d030400d00040303033c0cc007c0d
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2328t⟩
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  decide +kernel
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 430907357
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3037c0d03070c100c0c0cf03000d
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00ccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 430931357
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccf2f0fbc3200c8c320cc8c0d030400df0300300030c0c0007c0d
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 430939357
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333cbc3ef0c803230c833230340c10037c0c00c0c0c0007c0d
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 430947357
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d030400d3037c0c00c000c3030001
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330fbc3e300ccf230cbc320cc803e
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 430971357
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccf2f0fbcfd03f4cfd0cc8c3d030403d303003030c3c30f033c3d
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 430979357
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c01030403df03000100c000c3030c01
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3ef0f8c030cc8cf200c8c32f0c803e
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 430987357
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00c33230cbc3233c803d30f7c0c00c0c0c0307c3d
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 430995357
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c100f7c0c00c000c3030001
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300c33200c8c32f0c8cf2
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 430883377
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0f8c0300f833233c8c3e30c80c100c8c0c00c000cf033c32
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 1710883397
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc10cc80c13c33f0c3304c0cf03033000c3030ccc030c
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f330fcc3003c003f00cf3ef0f833efcfbf03
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 2990883397
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc3e0cc8cf2f00cc32030403200040303033c0cc007c32
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 4270883397
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb03230cbc3203070c100c0c0cf030032
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0ff3cbc3e3ccbf3233cbc03
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 8110883397
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc03f0f8003003c0c10cc8c0c00c000cf030cf2
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 10670883397
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200c8c32f0cbc0c00c000c30300c1
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303c00300f8c3ef0f8c03
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 11950883397
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f000fc03003c33233cbc0c00c0c0c0307c3e
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 15790883397
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0040c10ccbc0c00c000c3030c01
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc0330fbc3e000fc03
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 17070883397
noncomputable def c2345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc0333cbc3e00fcc32f0cbc0c00c0c0c0304332
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2345t⟩
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  decide +kernel
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 18350883397
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff00c003300c03f33c80c10cc8c0c00c000cf033c3e
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 20910883397
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc833233c80c13f33fcc0f04cccfc300ccf03003003c0c0c3c33ccc
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cfffc3fc0fcc3f00ff3ef3fbffe0c0c03f
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 23470883397
noncomputable def c2348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffcfe03f8cfef00cc3e03c8cf203040303033c0c0ccbc3e
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2348t⟩
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  decide +kernel
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 24750883397
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f3fbffef0f8cf23fcbf3e0304f0cfc30c0c00c0330f030332
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3fff0fc03f30fc3c3030fcc3ff0ff3f
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 430891437
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337c3c03070c100f303c00c0c30f0c0c3c
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00ccf2f3cbc3eccc8f323337ccd0ccbf32
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 430899437
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00cb0c1c034ccdf0f000100c3c3030f00c1
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00ccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 430907437
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd03070c1033703c30f3c3000c0c3000f3c3c
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00c03ec0fbc3efcc8cf20ccb3323ccbcf2
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 430931437
noncomputable def c2353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3c0ccf00f3cfffc03ff03ffc0f03c3cfc0fcf00cfc00f30000c3f0303c3c3f3f0
noncomputable def c2353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffc3fc00ff3c33c0f830f20f3c8ff3e3ff340fcd0ff34f0cd003040cc10cf340332
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2353t⟩
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tl.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tr.values = true := by
  decide +kernel
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 430939437
noncomputable def c2354tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xec94a4f4003ca5293d0001294a4740004a522010001764a47400382ec93d0000000c805f188008aac8c620022ab231a8000ba000000000600efa8000ba001de0022ab00003252201
noncomputable def c2354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7c63294a516318ca5294501df294a515f18b2529458c62c94a514ef8ca5294501dec94a515f18dd929458c63764a514077dd929457c620bb251631882ec9453be3764a514ef8b252945
noncomputable def c2354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028781951301) c2354tll c2354tlr
noncomputable def c2354trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8c620bb2328077dd928ca3be20bb2329f1880178b28c62005e2c9f1882ec8ca000ec949e48077800058e000e000de4800000643827c62005d956318801765500012910e08003ca52792
noncomputable def c2354trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef580004038c56000100e318ca528ca3be3294a329f18ca528ca8c620001779f18b2528ca8c62c94a328077b2528ca7c63764a32a318dd928ca3be2c94a328077ca528ca
noncomputable def c2354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028877002954) c2354trl c2354trr
noncomputable def c2354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078132821) c2354tl c2354tr
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5e5293252bb240bb00018000), (unpackWindows 6 3 5 0x2318be313be203bc0038000), c2354t⟩
theorem c2354tll_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354tll.values = true := by
  decide +kernel
theorem c2354tlr_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354tlr.values = true := by
  decide +kernel
theorem c2354tl_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028781951301) c2354tll c2354tlr (by decide +kernel) c2354tll_closed c2354tlr_closed
theorem c2354trl_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354trl.values = true := by
  decide +kernel
theorem c2354trr_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354trr.values = true := by
  decide +kernel
theorem c2354tr_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028877002954) c2354trl c2354trr (by decide +kernel) c2354trl_closed c2354trr_closed
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078132821) c2354tl c2354tr (by decide +kernel) c2354tl_closed c2354tr_closed
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 430971437
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fcfd0cc8cf2f0f00c100c3c3030f0cfd
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 430979437
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0333cbcfd0cc8c3ef0f7c010304c3c00c3c30f0f0cfd
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 430987437
noncomputable def c2357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fcfd0cc8cf2f0f00c100c3c3030f0cfd
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2357t⟩
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  decide +kernel
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 431011437
noncomputable def c2358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccf2f0fbcfd0304cfd0cc8ffcf3f03fcf0f0030f0c0c3c33f3ffc
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2358t⟩
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  decide +kernel
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 430883457
noncomputable def c2359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00ccf230fbc3ef0040c100c0c3cf0f0332
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2359t⟩
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  decide +kernel
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 430883477
noncomputable def c2360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030cc8cf2f0f80c100c0c3cf0f3c32
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2360t⟩
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  decide +kernel
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 430883497
noncomputable def c2361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccf2f0f80c100c0c3cf0f0332
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2361t⟩
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  decide +kernel
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 4270883537
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d7380003826bae0000e080004e6320139ce0000e0ae73800038201e20022ab000381159c400000000600000567318000008ace6700000003201
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b9a0021d5e2b701156ce3c56000100cf15a2b374f000e000e248003ce6389200013190e08078800058e01e359cd639cd70000ba2
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x455159d6730011398c0018000), (unpackWindows 11 3 5 0xd75c078b9ae8adcb734f15bae7b9ce739c0038000), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 5550883537
noncomputable def c2363tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x5a2be1a5a001e14d5345a2010a5a30880429681cd0084cb0736f8532c0000000c0000153c3000004d53c7001c84d534
noncomputable def c2363tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xb9e1b6f7c2e762dbdf1a9d8b6f7c76762dbdf277ef86d745a202aa5a30880aa9689df018b5d277c0aad74
noncomputable def c2363tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 208489965928) c2363tlll c2363tllr
noncomputable def c2363tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xf0c40189ab6f8671f76dbe19c0000031005d9eab6f7c76786dbdf0b9eab6f7c6a7aadbdf0d2edbe19c
noncomputable def c2363tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x3107022d6aa99225ac2aa6489770aa99225ac21a64896b04299225dc10a64892d68699225dc21a6489
noncomputable def c2363tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 48738493577) c2363tlrl c2363tlrr
noncomputable def c2363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 114321747836) c2363tll c2363tlr
noncomputable def c2363trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x7678697e49d9d0a5f922e78697e49a9e1a5f9234ba649d68b9d0a5f921cd54f2c3801c00cd120073c33449a9d0a5f92
noncomputable def c2363trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x226800102389aa649f09f769927c234b000200e77ef85da66a7aa97e49d9eaa5f929df010769a77c0a9da6
noncomputable def c2363trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 49906605970) c2363trll c2363trlr
noncomputable def c2363trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2268002aab89a000a98e26adbf0877ddb6fc21cb5884e2577dd000610d688021a4f5a2be1693cb5a14e257
noncomputable def c2363trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1dc2ab62bf6b086d8afddc21b62bf6b0aad8afdac18b62bfc220186adf08af85ab7c2202a6adddc18b62bf
noncomputable def c2363trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 135090154155) c2363trrl c2363trrr
noncomputable def c2363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 56593045055) c2363trl c2363trr
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30937189134) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 2 6 0xb6faad86d62d02aaa9869429be10184d585321301054f0083c3003000), (unpackWindows 15 2 6 0x7706b07676a72e7c225a29df7dd89a2d61cd34b007000), c2363t⟩
theorem c2363tlll_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tlll.values = true := by
  decide +kernel
theorem c2363tllr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tllr.values = true := by
  decide +kernel
theorem c2363tll_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 208489965928) c2363tlll c2363tllr (by decide +kernel) c2363tlll_closed c2363tllr_closed
theorem c2363tlrl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tlrl.values = true := by
  decide +kernel
theorem c2363tlrr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tlrr.values = true := by
  decide +kernel
theorem c2363tlr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 48738493577) c2363tlrl c2363tlrr (by decide +kernel) c2363tlrl_closed c2363tlrr_closed
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 114321747836) c2363tll c2363tlr (by decide +kernel) c2363tll_closed c2363tlr_closed
theorem c2363trll_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363trll.values = true := by
  decide +kernel
theorem c2363trlr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363trlr.values = true := by
  decide +kernel
theorem c2363trl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 49906605970) c2363trll c2363trlr (by decide +kernel) c2363trll_closed c2363trlr_closed
theorem c2363trrl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363trrl.values = true := by
  decide +kernel
theorem c2363trrr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363trrr.values = true := by
  decide +kernel
theorem c2363trr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 135090154155) c2363trrl c2363trrr (by decide +kernel) c2363trrl_closed c2363trrr_closed
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 56593045055) c2363trl c2363trr (by decide +kernel) c2363trl_closed c2363trr_closed
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30937189134) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 8110883537
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c13ff3cfc0ff3ffc03f0f3cfcf0c3c00c03f0f0f0cfc
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03fcc3ff0ff0ff00fcfefffbc3e33c8ff2fcfbf03
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 10670883537
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33203043c13ff3cfc0ff3ffc03f0f3cfcf0c3c00c03f0f0f0cfc
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccfff0ff03f30fc0ffffbf3ef3fbc3e3fc8c3e3cfbc03
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 11950883537
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c83c10ccbffc0ff0ffc0304cfcfcf00fcf0f00300fc0c3c3cf3cfc
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0f003cc0f3c3fcc3f00ff03fffbc3efcfbcfe000ffc3
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 14510883537
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b6f59c48ade0455b30f15a2adbbc3c577ab6ef000381159c400017ace6700788008aac00000000600000567318000008ace670078d5b7aac
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf15a2b37cf3c577acdf3c0038003892000f398e248f15800040300013190e08078800058e0000000c8040004e6320100000190e08078d67358e
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385777743564) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xab6edbd408adeb3456759cef56a2ad0011398c0018000), (unpackWindows 4 3 5 0x1e278ac0038000), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385777743564) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 17070883537
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef00fc3f3fcbc3ef0c833233cbcfe
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 18350883537
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc03f0ffcfff0fbcfe0cc8cf23fcbffe
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 20910883537
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc03f0ffcfff0fbcfe0cc8cf23fcbffe
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 23470883537
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef00fc3f33fbcfe33c8ff2f0f8ffe
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 24750883537
noncomputable def c2372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf0c3c00c03300fc3c3c
noncomputable def c2372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83c10ccbffcf3f03fc3ff00c1
noncomputable def c2372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2372tll c2372tlr
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3fc3c3fc0fcc3fffbc3efcfbcfef00ffc3
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2372t⟩
theorem c2372tll_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tll.values = true := by
  decide +kernel
theorem c2372tlr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tlr.values = true := by
  decide +kernel
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2372tll c2372tlr (by decide +kernel) c2372tll_closed c2372tlr_closed
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 430891557
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc13cf3f3c0307c3c0cf303c00c003c30f333c
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3fcfbc03fc0fc3e0cf83323337ccd33c8f3e
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 430899557
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340c1c307c3c00c0c3c000400d
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00ff3233cbcf20ccb332c0c8c32f0c8f32
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 430907557
noncomputable def c2375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0cf333c3cf0c3c00c003cc0f3c3c
noncomputable def c2375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ccdf3340cdc304cc1f3070cd
noncomputable def c2375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2375tll c2375tlr
noncomputable def c2375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfb03ef0fbcf23ccbf3233c803e
noncomputable def c2375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc033cfbf3e300cf03
noncomputable def c2375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2375trl c2375trr
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2375t⟩
theorem c2375tll_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tll.values = true := by
  decide +kernel
theorem c2375tlr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tlr.values = true := by
  decide +kernel
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2375tll c2375tlr (by decide +kernel) c2375tll_closed c2375tlr_closed
theorem c2375trl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375trl.values = true := by
  decide +kernel
theorem c2375trr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375trr.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2375trl c2375trr (by decide +kernel) c2375trl_closed c2375trr_closed
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 430931557
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3cf3f3c0307c3c00c033030f033c
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0fc3ef33433233cbf3e
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 430939557
noncomputable def c2377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3c37f0df03400d303430d0c07f3c0007c3c00c0c3c3cf00c1
noncomputable def c2377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3fcfbcf2f0fbc03fcc83323cc8c32f334032f0c8cf2
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2377t⟩
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  decide +kernel
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 430947557
noncomputable def c2378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c10334ccd0cf0f3c00c0c3cf0f3f3c
noncomputable def c2378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00ff03330cf3e33cbc3e0cfbf3e
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2378t⟩
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tl.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tr.values = true := by
  decide +kernel
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 430971557
noncomputable def c2379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fcfd0cc8cf203040fd00c0c3cf0f0cfd
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2379t⟩
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  decide +kernel
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 430979557
noncomputable def c2380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330fbc3e0cc8cfdf3f4cf2f0f40c130f7c3c00c0c3cf0040fd
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2380t⟩
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  decide +kernel
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 430987557
noncomputable def c2381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc030cc8cf230f80fd33f7c3c00c0c3c0307cfd
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2381t⟩
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  decide +kernel
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 2990883577
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303ccfef0f80fef3f833230cbc32c00403030f3c3c0304cf2
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 11950883577
noncomputable def c2383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f000ccfef3fbc03f0f833233cbc3c00c0c3c03040fe
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2383t⟩
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  decide +kernel
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 15790883577
noncomputable def c2384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f33fbc3e03fbcfe33c80c10ccbc3c00c0c3cf004c3e
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2384t⟩
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  decide +kernel
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 24750883577
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfe03f8cfef0f8cf23fcbf3e0304f3cfcf0c3c00c0330f0f0332
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0fffc330ffcc3f00ff030f0cf3f
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 1710883597
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c030433cccf0f3cc0f0c3c00c033000f3c3c
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccc3f30c0cff00ff0333cbc3efcf80c3
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 4270883597
noncomputable def c2387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf2300f80332003040cc10c3c8033c30cf0c03c000c003303c0f0f33c
noncomputable def c2387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33f3cc30330c3cc3ff30c30c3cc30f300330cf8f33efc00ff0c3
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c2387t⟩
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tl.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tr.values = true := by
  decide +kernel
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 5550883597
noncomputable def c2388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03e0c3c83cf20f30430c10330403323ccf0f03c00cf00330000c0c03030cc000c1
noncomputable def c2388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf3003c3cc3ff30cc30f0330c30c3fc30ff0033ccfb0003c030f0cc3
noncomputable def c2388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c2388tl c2388tr
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c2388t⟩
theorem c2388tl_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tl.values = true := by
  decide +kernel
theorem c2388tr_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tr.values = true := by
  decide +kernel
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c2388tl c2388tr (by decide +kernel) c2388tl_closed c2388tr_closed
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 8110883597
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323cf3f3c0307c3c00c033030f033c
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff30c0cf333ff03f0fbf3ef00c0c3
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 10670883597
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f0fbf3c0304332f0f033c00c033030f0f3c
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcc3033cccffc0c0c33cfbf3ef00ccc3
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 11950883597
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0333cbc3efcfbf3c0307c3c00c0c3c3cf0332
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cf0ffc3c0cf303fc0ffc0fcc3003c30f
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 14510883597
noncomputable def c2392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3ef00c0ff030433200c0c3cf0f0cf2
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2392t⟩
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  decide +kernel
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 17070883597
noncomputable def c2393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc0303fc33233cbc3c00c0c3c0304c3e
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2393t⟩
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  decide +kernel
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 18350883597
noncomputable def c2394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff00cc3f03fc33233cbc3c00c0c3c0307c3e
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2394t⟩
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  decide +kernel
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 20910883597
noncomputable def c2395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0f3cfcf0c3c00c03300fc3c3c
noncomputable def c2395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc833233c80c10ff0ffcfff03c1
noncomputable def c2395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2395tll c2395tlr
noncomputable def c2395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3fffc3f30c3c3f00ff3ef3fbffefc0fc3f
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2395t⟩
theorem c2395tll_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tll.values = true := by
  decide +kernel
theorem c2395tlr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tlr.values = true := by
  decide +kernel
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2395tll c2395tlr (by decide +kernel) c2395tll_closed c2395tlr_closed
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tr.values = true := by
  decide +kernel
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 23470883597
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe33c83f2f0f80c100c0c3cf0f0332
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc030ff8ffefffbc3f
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 24750883597
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ef3f8ff20cc8cf2f0f8f3cfcf0c3c00c0330f0f00c1
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffffc3f0ffcc3f00ff030f0ff3f
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 494899217
noncomputable def c2398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fc320cc8cf23037c0d00c30010304c32
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2398t⟩
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  decide +kernel
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 494907217
noncomputable def c2399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fcf2f0fbf32ccc8f3233cbc32c0c8c32303403003070c1f034332
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2399t⟩
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  decide +kernel
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 494915217
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8c0df034032f0040c100c0001300400d
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300cc3e0cc8cf200fbc3e
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 494931237
noncomputable def c2401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d0304cc1f30400c303033000c3030ccc3c0c
noncomputable def c2401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3fcfbc03fc0fc3e0cf83323c37f0d33c8f3e
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2401t⟩
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tl.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tr.values = true := by
  decide +kernel
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 494931257
noncomputable def c2402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccf2f0fbc3200c8c320cc8c0dc0040c1f0300300030c0c0007c0d
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2402t⟩
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  decide +kernel
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 494931277
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0c13037c0d3033c0c00c000cc0300c1
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00ccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 494931297
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df037c01030400df03000100c000c3030c01
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00fc3e000f00333c803e30cbc320cc8c3e
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 494931337
noncomputable def c2405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fc0d0cc8cf2f0300c100c000c3030c0d
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2405t⟩
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  decide +kernel
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 494931357
noncomputable def c2406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccf2f0fbc3200c8c320cc8c0d030400df0300300030c0c0007c0d
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2406t⟩
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  decide +kernel
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 494931377
noncomputable def c2407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320034c0df037c0c00c000c30300c1
noncomputable def c2407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300c03ef0c833233c8c3e
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2407t⟩
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tl.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tr.values = true := by
  decide +kernel
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 494931437
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103304303c0f0f0033c3fcc030f0000c0f03003cc03cf0
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f003fcf0c3cf23c0f8ff3e00f3403323fc3430cd0f33430f2
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 494931457
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x37c010307c3c00c003c30f0c01
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300c03ef03433233c8c3e
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 494931477
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00c33230cbc3233c80c13034c3c00c003cf0f3c0d
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 494931497
noncomputable def c2411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00ccf2f034332f0f80c10034c3c00c003cf0f0c0d
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2411t⟩
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  decide +kernel
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 494931557
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df034f3cfcf00c130f3c3c00c033000f033c
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30fc3efcfbc03f334332fc340cd3334cf2
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 494939217
noncomputable def c2413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00c33230cbc3233c8c0df0340c100c00010034032
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2413t⟩
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  decide +kernel
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 494947217
noncomputable def c2414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0f8c0300f833233c8c3e30cbc0d00c800d00c00c13037c32
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2414t⟩
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  decide +kernel
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 1774955217
noncomputable def c2415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c803230c8f0df03430dfc37cc10304cc1ccc0030c0c03300004c0d
noncomputable def c2415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303ccc3f00ff03f30ff3e0cf8f3ef3c8f32fcc8cf2f0f8003
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2415t⟩
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tl.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tr.values = true := by
  decide +kernel
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 494971237
noncomputable def c2416tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccc033c0c3330cf000c3030f0c3cf0
noncomputable def c2416tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0cf733d3cf4c3dc304cc1f307c3d
noncomputable def c2416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2416tll c2416tlr
noncomputable def c2416trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8ffdf3f43fdcff7ffd
noncomputable def c2416trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcfbc03330f33ef3cbc3e0cf8f3e
noncomputable def c2416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2416trl c2416trr
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2416t⟩
theorem c2416tll_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tll.values = true := by
  decide +kernel
theorem c2416tlr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tlr.values = true := by
  decide +kernel
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2416tll c2416tlr (by decide +kernel) c2416tll_closed c2416tlr_closed
theorem c2416trl_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416trl.values = true := by
  decide +kernel
theorem c2416trr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416trr.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2416trl c2416trr (by decide +kernel) c2416trl_closed c2416trr_closed
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 494971257
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333cbc3ef0cbcfd30c8332f0f40c130f7c0c00c3c30c004cfd
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 494971277
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfd03070c100c3c30f030c3d
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 494971297
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c01030403d3033c0c00c0c30f0c0c01
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3ec00cc0333c803e33f7cfd0cc8c3e
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 494971337
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc030cc8cfdf3f4cf230f7c0c030400c00c3c303033c3d
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 494971357
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f433233c8c3df0f7c0c00c3c300304cfd
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 494971377
noncomputable def c2422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00ccf2f3f433230f8c3df0f7c0c00c3c300304cfd
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2422t⟩
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  decide +kernel
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 494971437
noncomputable def c2423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f433233c8c3df0f7c3c00c3c300304cfd
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2423t⟩
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  decide +kernel
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 494971457
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0333cbcfd0cc8c3ef0f40c130f7c3c00c3c30f004cfd
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 494971477
noncomputable def c2425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00c332f3f7c3233c8c3df0f7c3c00c3c300304cfd
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2425t⟩
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  decide +kernel
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 494971497
noncomputable def c2426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f433233c8c3df0f7c3c00c3c300304cfd
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2426t⟩
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  decide +kernel
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 494971557
noncomputable def c2427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f433233c8c3df0f7c3c00c3c300304cfd
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2427t⟩
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  decide +kernel
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 494979217
noncomputable def c2428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00ccf230fbc3e30f7c3d00c3c010304332
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2428t⟩
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  decide +kernel
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 494987217
noncomputable def c2429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030cc8cf2f0fbc3d00c00c130f7c32
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2429t⟩
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  decide +kernel
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 494995217
noncomputable def c2430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccf2f0fbc3d00c00c130f4332
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2430t⟩
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  decide +kernel
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 495011237
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13333ccc03040cc00c000cc0330cc
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0333cbcf2f0f8f32f0f4332cccbf32
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 495011337
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330f0cfc300cc3033c0c00c0330003030c
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30fc3efcfbc03fcf433230f7c3d3cf4cf2
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 495011437
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030cc8cf2f0f8cfd0304c3df0f7cfd
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 495011457
noncomputable def c2434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fc3d0cc8cf2f3f00c100c00fc33f0c3d
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2434t⟩
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  decide +kernel
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 495011477
noncomputable def c2435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc030cc8cf230f80c130f4cfc00c00fcf3f3c3d
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2435t⟩
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  decide +kernel
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 1775027217
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f20fcf403320ccf43fc13c0f40f3d3c304cff000304c0f0000c3c03030fc033c1
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f3c03c330f0ff0c33c33cf0cffc3fc00c30fe033f80f3e3c0f8333e0fcf8f0c3
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 558883217
noncomputable def c2437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330fbc3e0cc80300304cf2
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2437t⟩
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  decide +kernel
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 1902883257
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x6438274667000003826ba330000038299ce7000003820000006f7be6139ce7000003828cce700000382000f30001be619b5ca000002010000000003201000180037bdd0000000000018001e7800000da0000f80001bdd03cdae0000056c000070037be61
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x170037ba7301e6d0001b76f000f70001ba730000700374c5f01e6d00000403000f300008c370000006f74c5f000f30037b6ee3cdae000048aa000070037cbce0000700003992000f30000068e9b5d1000009920000006f7cb9e0000706f7b9f2
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3740779394) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x6f7b0037b0001b0000300000), (unpackWindows 11 4 5 0x6ba33000f39b5d13cdae01e6d746678cce799ce739ce70000700000), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 3) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 3) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 3) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3740779394) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 3182883217
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ccf2f0fbc0330cbc3200c30010304332
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 8302883237
noncomputable def c2440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8cf20304cc1f30400c303033000c3030ccc3c0c
noncomputable def c2440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3ff03330ff3e0cf8f3ef00fcc3
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2440t⟩
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tl.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tr.values = true := by
  decide +kernel
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 8302883257
noncomputable def c2441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303ccf2f0c8332f0f8032c0040c1f0300300030c0c0004c32
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2441t⟩
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  decide +kernel
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 8302883277
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0c100cb0323033c0c00c000cc0300c1
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc3ef00cc0ffcc8cf20ccb3323ccbcf2
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 8302883297
noncomputable def c2443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300c003c00fc0333c80c10cc8c0c00c000cf033c3e
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2443t⟩
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  decide +kernel
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 8302883337
noncomputable def c2444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ccf2f0fbc03f0300c100c000c3030332
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2444t⟩
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  decide +kernel
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 8302883377
noncomputable def c2445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200c8c32f0cbc0c00c000c30300c1
noncomputable def c2445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0300f8c3ef0fbc03
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2445t⟩
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tl.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tr.values = true := by
  decide +kernel
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 8302883397
noncomputable def c2446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc03f0f8003003c0c10cc8c0c00c000cf030cf2
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2446t⟩
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  decide +kernel
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 8302883457
noncomputable def c2447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbc010307c3c00c003c30f0c01
noncomputable def c2447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0300f8c3ef0fbc03
noncomputable def c2447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2447tl c2447tr
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2447t⟩
theorem c2447tl_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tl.values = true := by
  decide +kernel
theorem c2447tr_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447tr.values = true := by
  decide +kernel
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2447tl c2447tr (by decide +kernel) c2447tl_closed c2447tr_closed
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 8302883477
noncomputable def c2448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3e0cc8cf2f00c0c130c8c3c00c003cf0f3c32
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2448t⟩
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  decide +kernel
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 8302883497
noncomputable def c2449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc03f0f8c03003c0c10cc8c3c00c003cf0f0cf2
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2449t⟩
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  decide +kernel
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 8302883537
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf07ffc03043fc33f3cfc3ff3f3cf0f0f3c00f003003c03f030f00fc
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0fff0cc0f3c3ff03fffbc03fcf8cf23fcbc3ef3fbcc3
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 8302883577
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303ccfef0f80fef3f8cf20cc80f2f0f003000f0c3c0304c3e
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 8302883597
noncomputable def c2452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3efcf8332fcf00c133cbc3c0cf003c00c033030f0f3c
noncomputable def c2452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033fcc3303ff03f00c303030fc0f
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2452t⟩
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tl.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tr.values = true := by
  decide +kernel
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 14702899217
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8ccdf33403203070c100c3c30000700d
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3ef00cc3ffcc8cf20ccb3323ccbcf2
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 14702907217
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f323337ccd0ccb0c10337c3000c0c3003070cd
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0300ff03fc0fbc3e33cbcf200f8c03
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 14702915217
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3ff3cbc3e3ccbf3233cbc03
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 14702939217
noncomputable def c2456tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b5f08420f5af7c21083d000e0ada0d4003c210835000f68420d4076c21083d00010842074000421020100016840805ef98000aa000000000600ed98000aa00000000c80400056d081d
noncomputable def c2456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6bde0056d35ef78015b4d7bde0ada0f4ed782b683d6bde0ada0f40768015b4d6bdf5b420f4076d6d083d3b5f5b420f5af7da1083d01db68420f4ed7da1083d7bdf68420f5ef7d6d083d
noncomputable def c2456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128091351101) c2456tll c2456tlr
noncomputable def c2456trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7bdf6841f08076d6d07c23b5f6841f09ef7c2107c201db6841f09af7da107c23b5f0841f08003da1069201db0841f08003800369200010810e08076800058e000f0841a49af7c2107c2
noncomputable def c2456trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1af780089af7bde00226bdef580004037bde0055f68ed5800040301da00226bdef782b67c27bde0001758ed782b67c26bdf5b41f09ef7d6d07c26bde0ad9f09af780157da
noncomputable def c2456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020011546562) c2456trl c2456trr
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xad800ad6d0b42108400018000), (unpackWindows 6 3 5 0x1ef7b5ef3b5e03b40038000), c2456t⟩
theorem c2456tll_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456tll.values = true := by
  decide +kernel
theorem c2456tlr_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456tlr.values = true := by
  decide +kernel
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128091351101) c2456tll c2456tlr (by decide +kernel) c2456tll_closed c2456tlr_closed
theorem c2456trl_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456trl.values = true := by
  decide +kernel
theorem c2456trr_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456trr.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020011546562) c2456trl c2456trr (by decide +kernel) c2456trl_closed c2456trr_closed
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
