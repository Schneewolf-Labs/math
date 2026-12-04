import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c442M : Machine 4 := unpackMachine4 1365443577
noncomputable def c442tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f003cc0f0c3cccc30f000c30300cc33f0
noncomputable def c442tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc10304cc1f3070fcccf0f3cfcf33fc
noncomputable def c442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c442tll c442tlr
noncomputable def c442trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33830e3c3bf0ef3c8ff20cc80f233cbff2
noncomputable def c442trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0ff338cc33f0fc0f
noncomputable def c442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c442trl c442trr
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442tll_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tll.values = true := by
  decide +kernel
theorem c442tlr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tlr.values = true := by
  decide +kernel
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c442tll c442tlr (by decide +kernel) c442tll_closed c442tlr_closed
theorem c442trl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442trl.values = true := by
  decide +kernel
theorem c442trr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442trr.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c442trl c442trr (by decide +kernel) c442trl_closed c442trr_closed
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 1397443577
noncomputable def c443tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f0c0f333c03c30f000c3030ccc03f0
noncomputable def c443tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c13307cc1cff0ffc33f3cfc0ff3ffc
noncomputable def c443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c443tll c443tlr
noncomputable def c443trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbff20cf8f3ef3c83f2ff0433233c8ff2
noncomputable def c443trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3f0fc0f3ffbffe330ff0f
noncomputable def c443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c443trl c443trr
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c443t⟩
theorem c443tll_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tll.values = true := by
  decide +kernel
theorem c443tlr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tlr.values = true := by
  decide +kernel
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c443tll c443tlr (by decide +kernel) c443tll_closed c443tlr_closed
theorem c443trl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443trl.values = true := by
  decide +kernel
theorem c443trr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443trr.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c443trl c443trr (by decide +kernel) c443trl_closed c443trr_closed
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 2632643577
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc8cc1f304c32c0040c100c3030c0f30c1
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc03330fcc30c38f0efcc8cf2f3cbf0e
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 2635843577
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbc32f304c320cc80c1c30703c00c3030c004cc1
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03ccc3fc3bc03f30c30ecc38cf203cb0f2f3c8f0e
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 2639043577
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32ccc8f32f0cbcc130c8332c307001030403c00c3030c0f0cc1
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f330c0c3c30fcc3fc3b30e3c3bcf2c3c8cf20c3bc03
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 2645443577
noncomputable def c447tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37d800037e0df6149d17337d80f145ccdf60fc51730078000048c000000006037d80000180000149d0600078527448c
noncomputable def c447tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bf149ec000e3c527b0fbe8f149eceefa3c527b0fbed2749ecdf6037bdf837d83def7e0000f49d27b3bbed2749ec
noncomputable def c447tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3837553735648) c447tlll c447tllr
noncomputable def c447tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfbe8defc41eefa000f104fbe806fc41eefa01bf1040004e83201eefafc527b0fb600002010000000c804fbe8003c41
noncomputable def c447tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bb63df8b51eed98a4ed47bb60078b51eed837e2d47bb64e93b513efaf7bf107bbebdefc413ed93a4ed44fb66293b51
noncomputable def c447tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4105600695361) c447tlrl c447tlrr
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081995250156) c447tll c447tlr
noncomputable def c447trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38009dc2df7749dbacb7dd8f16eb2df76fc5bac807d8004eb200014190e080004e93a1e00018a4e87807dd276eb2
noncomputable def c447trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7d8078a76df773a4e9d807de293a76df778a4e9dbbbee28bdc23efb3a2f70bbbece8bdc23efb8a2f70807dce93a76
noncomputable def c447trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021877698) c447trll c447trlr
noncomputable def c447trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7dd274627000e000e04c003ce8381301f6000189f7ddbdf8a7601f637e29db7dd8df8a7601f6f7e29d8fbe8000813
noncomputable def c447trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bbebdf885beefb8a4e16fbbe807885beefa37e216fbbece9385bdf763c518bf7ddbf1462f3efb3a4e16cfbee29385b
noncomputable def c447trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3839116133935) c447trrl c447trrr
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3839030168182) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1efc0df800f0fc5078a5274c5273a4def78def00df3a0c0018000), (unpackWindows 6 3 5 0x3bbe9f7ddf7603ec0038000), c447t⟩
theorem c447tlll_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tlll.values = true := by
  decide +kernel
theorem c447tllr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tllr.values = true := by
  decide +kernel
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3837553735648) c447tlll c447tllr (by decide +kernel) c447tlll_closed c447tllr_closed
theorem c447tlrl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tlrl.values = true := by
  decide +kernel
theorem c447tlrr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tlrr.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4105600695361) c447tlrl c447tlrr (by decide +kernel) c447tlrl_closed c447tlrr_closed
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081995250156) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trll_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trll.values = true := by
  decide +kernel
theorem c447trlr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trlr.values = true := by
  decide +kernel
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021877698) c447trll c447trlr (by decide +kernel) c447trll_closed c447trlr_closed
theorem c447trrl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trrl.values = true := by
  decide +kernel
theorem c447trrr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trrr.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3839116133935) c447trrl c447trrr (by decide +kernel) c447trrl_closed c447trrr_closed
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3839030168182) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 2651843577
noncomputable def c448tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e9684db6007a4dad6d801e909b5b6007a0ed09c0000000006033b7000018001dc000123007a35ad6d8
noncomputable def c448tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10840e08003da13b5100000190e08003cdadb510000000c804f9d8003b39000ed6b6d44003c26db51
noncomputable def c448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1070789034497) c448tll c448tlr
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf09da90c003b5b6a43000f36da90c07c80005273e760001c4c0038003713000f684290c0038ed086601f200136a80038009cba000136da0780004ed03820001684207800035b681e000109da07807c807686e
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57475970) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x84ed36d9adb0076b4263b42d08426d9b5ad6b40018000), (unpackWindows 4 3 5 0x3e7603e40038000), c448t⟩
theorem c448tll_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tll.values = true := by
  decide +kernel
theorem c448tlr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tlr.values = true := by
  decide +kernel
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1070789034497) c448tll c448tlr (by decide +kernel) c448tll_closed c448tlr_closed
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57475970) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 2664643577
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323307cc130cb00100c3030c0f00c1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03330cf3e33cbcf20cfbf3e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 2667843577
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323307cc130cb00100c3030c0f00c1
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03330cf3e33cbcf20cfbf3e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 2671043577
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323307cc130cb00100c3030c0f00c1
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00ccc3f30cf3e33cbcf20cfbf3e
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 3912643577
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccbcc1c0c833203070c100c3030c0f0cc1
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc03330fcc3cc38f0e33cbcf20c3bf0e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 3944643577
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccbcc1c0c833203070c100c3030c0f0cc1
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc03330fcc3ccf8f3e33cbcf20cfbf3e
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 5186243577
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30fc0fc00ccf2f3c8cc33cc8332ccc80c100c303cc307f32
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 7759043577
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0ce330c00f030433200c303c30f0cf2
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 7765443577
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f33c80ce330f33c030703c00c033030f0332
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 7768643577
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc10c040c1cff0f3cc3f000130f33f0c0f333000c3030c3c333c
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03ccc33f0ff0f300c30e0338cf200c83323fc8f03
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 7775043577
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f04f3cc3f33fcc0f0c3c00c00f00fc333c
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0c0ccc333c8ff20338fc3
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 7781443577
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33c80fe330c0c100c303c30f0332
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 7797443577
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070fccff00c130f333c00c03f0c0f0f3c
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccc333c8ff203f8fc3
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 7800643577
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c3f33fc030733c00c303c30f0f3c
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccc333c8ff203f8fc3
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 7807043577
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80fc030433230f033c00c003cc0f333c
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff03cf0ffc3c3c30fc80fe330cc0f
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 9026275577
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccc3f30fcf2fcc8cf2c00f332f034332c304030c0f00c13034f32
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 9026291577
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03c8cf2330c00d303703c00c003c0304332
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 9026371577
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d03043c130f40fcc3f303c00c00f0ccf33fc
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf330cfc333c83f23fcbc0f
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 9026379577
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d03043c130f70fc00c303cccf33fc
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccc30cc8cf23fc8fc3
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 10325443577
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0038c0e330c33203cb03c00c003c0304cf2
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 10357443577
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c83f203043c10cc80fcc3f303c00c00f0ccf33fc
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf330cfc330f833e3cfbc0f
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 11586243577
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccc3003cc0f0cc8cf200c303c0304003
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 14146251577
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f0fc33233cbcf20304ccd00c3c30c0f3ccd
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 14146275577
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc0f00c100c0c30f0c30c1
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcc300ff03f33cbcf2ccc8f32fcc8cc3
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 14146355577
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f0fc33233cbcf20304cfd00c3c30c0f3cfd
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 15432643577
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83323307cc130cbc01030703c00c3030c0070c1
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc3ffc3bc03330fc0e0c3bcf2fcc8cf23038f0e
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 15435843577
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc80f2cccb0320cc8f3233040c1c30703c00c3030f007cc1
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccc3fc38c03f30c30ecc38c0e33cbcf2f038f0e
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 15439043577
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc80c100c303cf0070c1
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccc3f30fc0e33cbcf2303b003
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 15445443577
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3320307cc1f004f3cfcf3f010cf0c3cf0f003c00c0330c0f333c
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30ffcce330fc3f0338f0efc38c0e33cbcf2f038cce
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 15451843577
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0400320030430c10cf04cff0300f0c0f0000c0c03030fc3f001
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30cf03f0c00c33030fc0cf00e00c38000e00cc830f20c0380f0e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 15455043577
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc003303bc0e330fcf20cc8cf2f004030c0f0c01030400e
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 15464643577
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f0ffcf230fbc3e030433200c303cf004cf2
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 15467843577
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323307cc1f0cbc0100c3030c0f00c1
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffcfbc03330c33ef3c8c3ef0f8f3e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 15471043577
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23307cc10ccbc0100c3030c0f00c1
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff00ccc3f30cf3e30fbc3e0cfbf3e
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 16712643577
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbcc1f0c833203070c100c3030c0f0cc1
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff00ccc3f30cf0e33cbcf20c3bf0e
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 16725443577
noncomputable def c483tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333cc0f0c3cf0f30f0cfc033000c3030ccc003c
noncomputable def c483tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332fcc8fc1ff07c320304cc1fcf30fccff3cc1
noncomputable def c483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c483tll c483tlr
noncomputable def c483trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bfcefc380ce333bc0e0c38ff233cbcf2ffc8f0e
noncomputable def c483trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f3cfff3f3f0ffc3fc0ccc3f30cc3f
noncomputable def c483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c483trl c483trr
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c483t⟩
theorem c483tll_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tll.values = true := by
  decide +kernel
theorem c483tlr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tlr.values = true := by
  decide +kernel
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c483tll c483tlr (by decide +kernel) c483tll_closed c483tlr_closed
theorem c483trl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trl.values = true := by
  decide +kernel
theorem c483trr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trr.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c483trl c483trr (by decide +kernel) c483trl_closed c483trr_closed
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 16744643577
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc03330cf3ef3c833efcf8332f307c320304030c0c303c3304cf2
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 16757443577
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f0cfcc0f333c03f30f00fc333000c303003c33f0
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83320f04fc1ff040c13304ffc0ff33fcfff3cc1
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe3cfbf3ef3fbff2f0f83f233cbcf23fc833e
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcfc3ff0ccc3f00ff03f30fc3f
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 18005443577
noncomputable def c486tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c0cf003cc0f0c3cccc30f000c30300cc33f0
noncomputable def c486tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcc13f07fc1cff00c13cf3f3cc3f0cc1
noncomputable def c486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c486tll c486tlr
noncomputable def c486trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef00ff0e0338cceffc830e33cbcf23fc8f0e
noncomputable def c486trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcffff0cc3f330fcc33f0fc3f
noncomputable def c486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c486trl c486trr
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c486t⟩
theorem c486tll_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tll.values = true := by
  decide +kernel
theorem c486tlr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tlr.values = true := by
  decide +kernel
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c486tll c486tlr (by decide +kernel) c486tll_closed c486tlr_closed
theorem c486trl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trl.values = true := by
  decide +kernel
theorem c486trr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trr.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c486trl c486trr (by decide +kernel) c486trl_closed c486trr_closed
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 18037443577
noncomputable def c487tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f33f0c0f333c03c30f000c3030ccc03f0
noncomputable def c487tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff04cc1f3043c13ff3ffcf3f03fccff00c1
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c487tll c487tlr
noncomputable def c487trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8f3efcf83fe3fcbff233cbcf20fc833e
noncomputable def c487trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3f0ffc3fc0ccc3f30fc3f
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c487t⟩
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tll.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tlr.values = true := by
  decide +kernel
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trl.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trr.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 20559043577
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8ffc03043c1c3f0cfc00c03f0c0f33fc
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0ffcfc33fc83ce330fc3f
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 20565443577
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f33fc3ff333c00c0330c0f30fc
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccc333c8ff20f38fc3
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 20568643577
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc10c040c13ff0cfccff0001ccf33f0c0f333000c3030c3c30fc
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccc33f0ff3f300c30e0f38cf200c83323fc8f03
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 20575043577
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf073fc3ff00c1c0f30fc00c00f00fc0cfc
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3f0fc3ff3fc30333c8ff20f38cc3
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 20581443577
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33c83fe330c0c100c303c33f0332
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 20597443577
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cff0ffc03070fc00c03f0c0f0cfc
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccc333c8ff20ff8fc3
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 20600643577
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04ffc0304cfc00c303cc3f33fc
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccc333c8ff20ff8fc3
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 20607043577
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233cb3fc3ff00c1c3f0cfc00c303c03f03fc
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0f0cfc33fc83fe330fc3f
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 21826251577
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf2330cccd00c303c0304332
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 21826291577
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cfccc303c8cf230fcccd03040cd0cf00300cc303cccf0332
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 21826315577
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffcfccf2330fc3f0304ccd00c303cccf0332
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 21826355577
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf2330ccfd00c303c0304332
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 21826371577
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40c10f04cfdc3f03fc00c03f0c0f33fc
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff330cfc333c83f23fcbc3f
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 21826379577
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43c133f73fc00c303cc3f00c1
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccc30cc8cf23fc8fc3
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 21826395577
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43c133f73fc00c303cc3f00c1
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcfc333c8ff2330fc3f
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 23125443577
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cfccc30338cce30fc0f203043320cf00300cc303cccf0cf2
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 23141443577
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33c8cfe330c0c100c303cf0f0332
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 23157443577
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fc80c10f04332c3f03fc00c03f0c0f33fc
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff330cfc333f83fe3ffbc3f
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 24386243577
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80c10cc8cf2c3f03fc00c303c03f33fc
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f330c3c33f0ccff
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 66243597
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x332330c030c0f00c1
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 130251217
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf32fcc8cc3c03433200c00c1c307332
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 130267217
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330ff32ccc8f32300fc3200c8c32c304030c0040c1c034332
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 130275217
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c034032c0c80c100c0001c0070c1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330ff320ccb3323cc8003
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 130291217
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3cc340cd0cc80c100c0c300cc300d
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 139899217
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb00d00cb032f0040c100c300130070c1
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fc0e300fc03003b00eccc8f32fcc8c0e
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 149499217
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30cc800e0304030300700d
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 159099217
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303200304c00d000cbc001000c00001300043001
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30cf003fc00c0003fc0c80332000383003
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 171899217
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00ccc330f833200fbc3e30c80c1c034c0100c3001f007c32
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 181499217
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc30ccb0cdcf3403ec0340c10f04c0100c00f03c0730d
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 1467899217
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1c034f010304cc1c3c33f000c3030ccc0c01
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ccc33f0cc0f03c803ec3373cd0cc833e
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 191099217
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3200304000d30037c001000c00001300043001
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c33c00ff0030030c003e3c0cbf03200cc83003
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 2) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 159131237
noncomputable def c519tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0307c30100304c0c1cc0300301000c0c030cc0c0c301
noncomputable def c519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc32030c83c32cf0c8c0fdcc304c03df00f7c0fd
noncomputable def c519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c519tll c519tlr
noncomputable def c519trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0300c38c30ef0c38f33200cc83332ccccbf332
noncomputable def c519trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c3fcc0c30c33c30c3303cf00cfc03ff00cf303
noncomputable def c519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c519trl c519trr
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c519t⟩
theorem c519tll_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tll.values = true := by
  decide +kernel
theorem c519tlr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tlr.values = true := by
  decide +kernel
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c519tll c519tlr (by decide +kernel) c519tll_closed c519tlr_closed
theorem c519trl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519trl.values = true := by
  decide +kernel
theorem c519trr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519trr.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c519trl c519trr (by decide +kernel) c519trl_closed c519trr_closed
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 191131237
noncomputable def c520tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc330c00ccc03030cccc0c030f0000c30030300c330f0
noncomputable def c520tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33df00f4033d30cf730c130307c0c10c304c03d
noncomputable def c520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c520tll c520tlr
noncomputable def c520trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfb33323cccbf332f0ff40332f03f403fd30ff43332
noncomputable def c520trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc30f30f3cc33f30ff0c3f0cf830c33c30c0cc3
noncomputable def c520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c520trl c520trr
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c520t⟩
theorem c520tll_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tll.values = true := by
  decide +kernel
theorem c520tlr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tlr.values = true := by
  decide +kernel
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c520tll c520tlr (by decide +kernel) c520tll_closed c520tlr_closed
theorem c520trl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trl.values = true := by
  decide +kernel
theorem c520trr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trr.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c520trl c520trr (by decide +kernel) c520trl_closed c520trr_closed
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 130331277
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb03d03f70fdc0040c100c0c3030330c1
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330cf32f0c8332cccbf32
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 130331297
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00cb0c1c0f40fd000700100c0c3030300c1
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f003300fc03ccc8f3230cbc320ccbf32
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 130331337
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320c30c00fd00304c03d303f4c00c0c0333030000c0303000033300c
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 139931377
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230cb03d03f70fdc0040c100c0c3030330c1
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc3fcc800e0ccb3323ccb00e
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 159131377
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303230cb0fdc0f40fd00cb0010304c0c00c0c3000070c1
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3c00cc03f00c00ec038f320ccb332fcc8003
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 171931377
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03d03f70fdc0040c100c0c3030330c1
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c0fbc03330ff320ccb3323cc803e
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 191131377
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40c100c0c3030330c1
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c03eccc8f32fccb03e
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 1410331397
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fcc3003ff32ccc8f32330f0fdc0f40fd030403030c0c0cc304332
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 3970331397
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230cb03d03f70fdc0040c100c0c3030330c1
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccc3f30c00ffcc8c030ccb3323ccbc03
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 7810331397
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c0332003f4c0fd0c30f300c003073030000c030300c030c03d
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 10370331397
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb03d03f70fdc0040c100c0c3030330c1
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc03330fcc33ccbf32f0c8332ccc8c03
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 16770331397
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03d03f70fdc0040c100c0c3030330c1
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fff320ccb3323ccbc03
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 20610331397
noncomputable def c533tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c330f0033c33330000c33030cf0c030f0
noncomputable def c533tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3043ccccf33030cccc0333c0cccc3330cc
noncomputable def c533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c533tll c533tlr
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cfccc3f00cfc33c30c30c3cc3300fc033200ff4c3fd303f4c03d330f4c33d333f40f32
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c533t⟩
theorem c533tll_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tll.values = true := by
  decide +kernel
theorem c533tlr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tlr.values = true := by
  decide +kernel
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c533tll c533tlr (by decide +kernel) c533tll_closed c533tlr_closed
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 139931457
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0cb0c1c0f40fdc007c0100c0c3030f00c1
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fc0e300fc033ccbf32f0c8332ccc8c0e
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 171931457
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c1c0f40fdc007c0100c0c3030f00c1
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc3ef00ccc33ccbf32f0c8332ccc8c3e
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 130331477
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30703d03f700100c0c3030f00c1
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cf32f0c8332cccbf32
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 130331497
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30703d03f700100c0c3030f00c1
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cf32f0c8332cccbf32
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 130331537
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc33ff033fccc3f0c3fcccff03ff0cc0f033f0000c3303003fc0c0fc
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c30ff0c0f3233ff403320c30cc0fd30ff40fc1cfff000c1300f40ffd
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 139931577
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230cb03d03f70fdc0040c100c0c3030f30c1
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f0ce300fc03fcc800e0ccb3323cc80ce
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 149531577
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfff33cfcccff03f3ccc0f0333ccc3f333f0cc3c33cf00ccc00030cc0c003300fcc33ff0
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc333f3830c303338033230338c3ce30ff4c0fd033f4c33d03304c03d33cf4cffd
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 159131577
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc80fdc3f433203070c100c0c3030f303d
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330c303fcc80cec33b303
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 171931577
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03d03f70fdc0040c100c0c3030f30c1
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f0fef00ccc3fcc8c3e0ccb3323cc80fe
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 181531577
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103f043ffc0cff333fccfff03ff0cc0f033f0000c3303003fc330fc
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c30ff0ccffe30ff80ffe0c30c033203cc80ffd303f4c3fd33ff4c0fe
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 191131577
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc80fdc3f433203070c100c0c3030f303d
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0ccc3fcc80fec3fbcc3
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 7810331597
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfff33cfcccff03f3ccc0f0333ccc3f333f0cc3c33cf00ccc00030cc0c003300fcc33ff0
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf0333cc3cf0f30c03320c30cc0cf30ff4c0fd033f4c33d03304c03d33cf4cffd
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 10370331597
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33fcc3033ff32ccc8f32330f0fdc0f40fd030403030c0c3cc304332
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 20610331597
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103f043ffc0cff333fccfff03ff0cc0f033f0000c3303003fc330fc
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffcc0ff0cf0c3fc330ffc033203cc80ffd303f4c3fd33ff430c3
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 139939217
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c0f403230c80c100c300130070c1
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330c00eccc8f32fccb00e
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 149539277
noncomputable def c549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf007301f033001300400cc030c3000c3030f0c0c0c
noncomputable def c549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf40fdf0f733d3cf7cc1c0f70c1fc040c13304c3d
noncomputable def c549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c549tll c549tlr
noncomputable def c549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00eccc8f32fcc8c32f0c803233f7cfdc0c8332
noncomputable def c549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fc033c0ff033c3bf0ef03830ecc38c03
noncomputable def c549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c549trl c549trr
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549tll_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tll.values = true := by
  decide +kernel
theorem c549tlr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tlr.values = true := by
  decide +kernel
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c549tll c549tlr (by decide +kernel) c549tll_closed c549tlr_closed
theorem c549trl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trl.values = true := by
  decide +kernel
theorem c549trr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trr.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c549trl c549trr (by decide +kernel) c549trl_closed c549trr_closed
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 149539397
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f400fd3c00400c1300f4c001f0004000c000c03030000073001
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0030c30c00030c00cf00300cc8c00e0c0c8f032fc0c8300e
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 2) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 149539477
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01f004c3cf0f3001f0c003c00c303030c303c
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d3cf703d30f7c3dc304cc13c07f010307cc1
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c551tll c551tlr
noncomputable def c551trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f320038332ccc8f32f3f4c3203f70fd33f7c32
noncomputable def c551trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc03fc0ccc3cc38f0e303bc0e0c3bf0e
noncomputable def c551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c551trl c551trr
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551trl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trl.values = true := by
  decide +kernel
theorem c551trr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trr.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c551trl c551trr (by decide +kernel) c551trl_closed c551trr_closed
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 149539597
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4f001003043001000c03030000f33001
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30c300e0030c000e0c0f400fd00cc8c00e
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 159139217
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb03d00cb03230040c100c0001c0070c1
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f003300fc03003b00eccc8f32fcc8003
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 171939217
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb03d30c80c100c300130070c1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330c03eccc8f32fccb03e
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 191139217
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f0c3330f03efcc803e030f332c0f4332c30403030040c100f4f32
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 130347217
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fccb3323ccbc03f0cb03d30c80c100c3001c304332
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 130355217
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc3fccb3323cc8c03f0cb03d30c80c100c3001c304332
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 130371217
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0f3fdc3f43fd0cc80c10f043f000c0cf03fc303d
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 1419979217
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20c38cc3330703d00c30300304332
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 149579217
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c3320c3b03d00c00c1330733d
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 7839179217
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30f4c03df00f4cc3d3030430c1000c0030100304f0c1
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f0cc0c30c33c30c330e00cc8333200c380c03
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 20639179217
noncomputable def c562tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c304c0c10c3040f01000c000f000c0400c1
noncomputable def c562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f4cc3df30f4c03d30f0433c13cf07c03d
noncomputable def c562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c562tll c562tlr
noncomputable def c562trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c38030e0cc380f32030c803320ccc83f32
noncomputable def c562trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc33c33cf0c30c30300c33030fc0cf0c3
noncomputable def c562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c562trl c562trr
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c562t⟩
theorem c562tll_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tll.values = true := by
  decide +kernel
theorem c562tlr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tlr.values = true := by
  decide +kernel
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c562tll c562tlr (by decide +kernel) c562tll_closed c562tlr_closed
theorem c562trl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trl.values = true := by
  decide +kernel
theorem c562trr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trr.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c562trl c562trr (by decide +kernel) c562trl_closed c562trr_closed
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 1451979217
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fc0f3cfbcf20cfbf3e0ccbcc1c0f40c100c30303304cf2
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 181579217
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc30ccb0fdcff433ec0f43c13f040c100c00f0330733d
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 1467979217
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d0304cc13f070f000c3030ccc33f0
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f330cfc3303c0f2c3f73fd0cc833e
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 14267979217
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303dccf4cc10f04fc1f3c3ff000c3c30fcc00c1
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc33e330cfc33ff433233f43fdcff40f2
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 191179217
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330f33d0cc833e00f703d00c00c1330433d
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 1416787217
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f30703d0ccb0c100c30300304cc1
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccc3f30cf0e33cbcf20c3bf0e
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 1419987217
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb03d0ccb332c304cc100c30300307cc1
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ff0e330fcc30c3b30ec3c8cf2f3c8f0e
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 1423187217
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3203cb332c0f43323cc8cc1f3040c100c3030c30403d
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc30ccc3f30cf0efc3830e33cbcf2cc380c3
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1435987217
noncomputable def c571tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3dd9084250407b8003c393dee000f0e6f7b8003c390000000c804076000048d00000000600f770000180bddc0000602f76000048d
noncomputable def c571tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f760078941bdd83c4250407a0f109413dd801e250407a621094101e90842504f766210941bdd98842504f760f10941
noncomputable def c571tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261560064321) c571tlll c571tllr
noncomputable def c571tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3dee0026ec8000621081e00003c420780038009bb200010840e0800062103823dd8000d586f76000356100000190e08000421081e
noncomputable def c571tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7be212bb2bdef084aec807be212bb23def884aec807bc212bb201ee01aaec8f7b806abb2bdee01aaec8f7bc212bb2
noncomputable def c571tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967225266) c571tlrl c571tlrr
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32749619521) c571tll c571tlr
noncomputable def c571trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf884217807bc21085e3def084217af7bc21085e000f884af480038f12bd23dee3c4aecaf7b8f12bb2000f084af48003c21085e
noncomputable def c571trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf7b807885ebdee3c42178003807885e01ee01e217807b8f1085e3def884217af7be21085e000e3c42178f7b8f1085e
noncomputable def c571trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33254606942) c571trll c571trlr
noncomputable def c571trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3def084192c003e210a43000e3c4290c07bc21064b3dee000d8aef7b800362b000e000d84c07b8000727bdee0001c9c003c210a43
noncomputable def c571trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7b807864bbdee3c4192c07b807864b3dee01e192c07b8f1064b01ef884192cf7be21064bbdef884192cf7b8f1064b
noncomputable def c571trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263036458571) c571trrl c571trrr
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967679070) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33167584178) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c0f10c42108400018000), (unpackWindows 5 3 5 0x5ef73dee03dc0038000), c571t⟩
theorem c571tlll_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlll.values = true := by
  decide +kernel
theorem c571tllr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tllr.values = true := by
  decide +kernel
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261560064321) c571tlll c571tllr (by decide +kernel) c571tlll_closed c571tllr_closed
theorem c571tlrl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlrl.values = true := by
  decide +kernel
theorem c571tlrr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlrr.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967225266) c571tlrl c571tlrr (by decide +kernel) c571tlrl_closed c571tlrr_closed
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32749619521) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trll_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trll.values = true := by
  decide +kernel
theorem c571trlr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trlr.values = true := by
  decide +kernel
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33254606942) c571trll c571trlr (by decide +kernel) c571trll_closed c571trlr_closed
theorem c571trrl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trrl.values = true := by
  decide +kernel
theorem c571trrr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trrr.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263036458571) c571trrl c571trrr (by decide +kernel) c571trrl_closed c571trrr_closed
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967679070) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33167584178) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 1439187217
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c13ff04f0c1f3fc000c103307c0f0f33c00330000c3c03003cc3c3f0
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30f3fc3cf00f0c30c3cc30303c3cf20cc38033230cf4cf3d0c3c83f0e
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 1448787217
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fc0f3cfbcf20cfbf3e0ccbcc1c0f40c100c30303304cf2
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 1451987217
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fc0f3cfbcf20cfbf3e0ccbcc1c0f40c100c30303304cf2
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 1455187217
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f330fcc33cfbcf20cfbf3e0ccbcc1c0f40c100c30303304cf2
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
